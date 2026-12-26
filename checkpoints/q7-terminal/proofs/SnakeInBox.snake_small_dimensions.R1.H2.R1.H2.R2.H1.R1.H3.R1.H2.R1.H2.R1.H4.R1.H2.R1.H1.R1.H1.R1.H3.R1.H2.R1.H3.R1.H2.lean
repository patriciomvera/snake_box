import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 84122371432581) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 7379454317793767399558) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (leaf 114910844559497))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844950634499))) (.fork (.fork (leaf 45631276212227) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015))))) (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118208171532435) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 48929945346069) (leaf 48930482233367)) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 101715631349911)))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 119307280490633) (.fork (leaf 119309428072601) (leaf 119309428007049)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 32437673631771))))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 6862900449933387776138)))))) (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 51129505521691))) (.fork (.fork (leaf 51129237069845) (leaf 51129237020685)) (.fork (leaf 51131384569877) (.fork (leaf 51131384569869) (leaf 85835946946058649289785356))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 34636831121435)) (.fork (leaf 34636831121431) (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 122606218043535))))) (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))))) (.fork (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 53328528793625) (leaf 53328528793617))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 7084274890716363292816))) (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523))))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))))) (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 127005338443943)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 26940786663461) (leaf 57727649128487)) (.fork (leaf 57727112241161) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128105521160357)) (.fork (leaf 128104447385737) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123400)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 96218878664867) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875)))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 33538393350187) (leaf 26941055131661))) (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403964941))))) (.fork (.fork (.fork (leaf 33538393350181) (leaf 59926672416781)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 105015240155307))))) (.fork (.fork (.fork (leaf 105015240155303) (leaf 105015105904783)) (.fork (leaf 131404458746027) (leaf 131403384971407))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 62125695688745)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 62125695639569) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 7084346957107568115856)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827363070096))) (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923))))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 103916265447603) (leaf 103915996995749)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 66524279021593))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 9150449853405433495704) (leaf 1531963))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 103916399583387) (.fork (leaf 105015911211163) (leaf 7010609527555859234970)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860061) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 1564735))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (.fork (leaf 34638576082975) (leaf 69823216705583)))))) (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588483047582) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198)))))) (.fork (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))) (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (.fork (leaf 48933703852103) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 99135754527527676485861384)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 7181279307))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (.fork (leaf 59928551710789) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (leaf 101553901350691461298487368))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 63228026216531)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 1744981)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46734814781461) (leaf 51133264076821)) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))))) (.fork (.fork (.fork (leaf 119311307530437) (leaf 119311307530389)) (.fork (leaf 121510330785989) (leaf 121510599237829))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733439179)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 138003676356811) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555816989))))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 51132995575837))) (.fork (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 52232909938719))))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 70925010329689) (leaf 53332690018337)) (.fork (leaf 70925010329681) (leaf 53332555800657))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (.fork (leaf 123710025179297) (leaf 123709890961617)) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 130307766132933) (leaf 130307766132901)))))) (.fork (.fork (.fork (.fork (leaf 128108474179749) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135))))) (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (.fork (leaf 128108608643271) (leaf 131407277777095)))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 135805726941383)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 57731273498665)) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712109) (leaf 59930565189677)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (leaf 59930162339885))) (.fork (.fork (leaf 110016824881924623630630988) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 139104127639781) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 8855504637150434525356)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 70926084202577) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057660081) (leaf 132506789224625)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))) (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 64329148571733) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719)))))) (.fork (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456441))))) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 68727732068411)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 139104127525053)))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 70927023726687) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140203773386943) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (.fork (leaf 70926621089889) (leaf 116061638510497148659695680))))) (.fork (.fork (.fork (leaf 116061638510497148659564608) (leaf 116061638510497148122693696)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))))) (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3391749))) (.fork (.fork (leaf 3416479) (leaf 3424517)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3490053))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3211529))) (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3375377)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3358995) (leaf 3490067))) (.fork (.fork (leaf 3178773) (leaf 3277079)) (.fork (leaf 3326231) (.fork (leaf 3375385) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (.fork (leaf 3490077) (leaf 3522845)))))) (.fork (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3490079) (leaf 3211559))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3522857))))) (.fork (.fork (.fork (leaf 3244331) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3408175) (.fork (leaf 3440943) (leaf 3457327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))) (.fork (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3342661)))))) (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3408201)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3391821) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3260753)) (.fork (leaf 3293521) (.fork (leaf 3375445) (leaf 3391829)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3490135))) (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3539291) (.fork (leaf 3277149) (leaf 3211615))))) (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (.fork (leaf 3490145) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3539297) (leaf 3375461)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3539303) (.fork (leaf 3457387) (leaf 3178861))))) (.fork (.fork (.fork (leaf 3162479) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3260783) (leaf 3285391)))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3391859))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3416479)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3178881))) (.fork (.fork (leaf 3244417) (leaf 3277185)) (.fork (leaf 3342721) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 1138823) (leaf 11678048302)) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (.fork (leaf 14228185172) (leaf 16107233392)) (.fork (leaf 16644104312) (.fork (leaf 17046757502) (leaf 11678081070)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 14228217940))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 17046790270) (.fork (leaf 105562780467216) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 100066161770526)) (.fork (leaf 105563719991326) (leaf 131951999451166))) (.fork (.fork (leaf 105564659515436) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 105565330604086) (leaf 123157516910646)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 139650191573046)) (.fork (leaf 105565599039546) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 139650862661696)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 139653010145376)))) (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 3, 43] (by decide)),⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 29, 45] (by decide)),⟨(m.upC 13 0 [5, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 10, 30] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 3, 51] (by decide)),⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 29] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [20, 29, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 63] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 63] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 1 [60, 53, 29] (by decide)),⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [63, 54, 46] (by decide)),⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.upC 62 0 [60, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 1 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 1 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 1 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 1 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 3 (by decide))⟩,⟨(m.bitC 39 4 (by decide)),⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 0 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 5 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.bitC 56 1 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 63 0 (by decide))⟩⟩,⟨⟨(m.bitC 63 2 (by decide)),(m.bitC 63 3 (by decide))⟩,⟨(m.bitC 63 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,151735020720141,46182978195470,151736094461967,81369497767952,151738241945617,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,50583172648988,59379802542109,182525104853022,340888606314527,340889143185440,393666775060513,464035519238178,85771840229411,94567933251620,94568470122533,376077273894950,376077810765863,393669996810280,393671070552105,499224186818602,23356280875,27651248172,57720213550,62015180847,62015639600,57718050865,62013018162,178140481753140,230917039886389,160547220000822,195734815412279,178140479787064,230921334984761,195732665831482,459649822396475,477242008440892,512426380529725,442056560644158,477244156055615,512428528144448,459649820430401,512430675628098,477242006474819,512426378563652,28725121093,398961164933269543421546567,58794086472,63089053769,55033827402,63089512523,63086891084,34536232497912903700558,178141555494991,204530908565584,239715280654417,239714206650450,169343313154131,239718501879892,459650896138325,486040249208918,521224621297751,486039175204952,521223547293785,450852653797466,521227842523227,486039173369948,521223545458781,21745864799,25503961185,29798928483,21206896741,208931102888038,195736424386663,208930563919976,490440443531369,543217001664618,477245765029995,490439906529388,472846644777069,490439904563310,543216462696559,208932176760944,204533591281777,208931637792882,490441517404275,486042933760116,486042931925109,490440980271222,552014705430647,490440978436216,481642737930361,552013629591674,34536448719079703908475,244119770468476,230925091967101,244119231500414,512434434576511,525629111111808,543221297156225,512434432610434,525628574109827,508035312357508,543222907768965,543220758188167,244120844341384,239722258862217,244120305373322,525630184984715,521231601340556,552018464051341,521231599505550,525629647851663,552019000922256,525629646016657,516831405510802,552017925083283,31947657364,33021399189,31410196630,31409672343,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,3664450022650534889795930886307,67385397412,66311000229,66310475942,66309427367,67384742056,67384217769,67383169194,60941766827,60940718252,56645750957,302267762492004626020765870,266113224183983,266113223659696,257312835670193,279308438048946,266113761120435,266113760596148,266113759547573,279307900653750,279307900129463,279307899080888,261711418069177,261707123101882,560817778692283,547623101763772,547623101239485,560817241297086,560817240772799,274910926442688,279308974526657,279308974002370,279308972953795,270508584964292,270504289996997,560818852565190,556420268658887,556420268134600,556420267086025,560818315169994,560818314645707,560818313597132,552017925607629,552013630640334,379611858025047785011482832,3723878398533908715133967536338,35421856170492501987540,295012731564574974149791958,24015403061363887770891570612670679,2525699939344351588941450088665,309522645737434884140306650,295005647204103767823323357,311907879299243541086212319,23909610725211147210976,2416152802,4026765540,6174249189,10469216486,36780085480,38390698218,40538181868,44833149166,3490025712,4026896626,11543089396,37853958390,38390829304,41612054778,45907022076,129757137703165,120959970414846,120959969890559,129756063437056,129756062912769,411265941475586,398071264547075,398071264022788,411265404080389,411265403556102,391704363136410020340699399,391706724319651455163306248,33650680691584670011657,31289353326164871090442,33650536567599693697291,394124871286943072905269516,33945864629959086248205,191337842970894,200133935993103,186939257491728,200134472864017,472847183614226,481643276636435,468448598135060,481643813507349,472846644646166,481642737668375,226526510551320,235322603573529,222127925072154,508035851194651,516831944216860,503637265715485,516832481087774,508035312226591,516831405248800,2525699939344351588937154498849,110874169634,2476177510334501902959153615139,2476177510334501902959958921508,37635807919851809476902,379619974628471217820340520,257527913381994995692802346,2079965361398734984301899256108,3842715805273699079909148070189,276870726549865660946780463,111947911472,102821105969,110876397874,114094936371,461828554846805744978694453,473913975381508598435877174,2476177510334555939557612818743,494455678061052546466844985,2535607095586705494856107430202,23041778044314926414897535674814780,2367220645020199975997378335037,2060145022143449308805405741374,2476152119350389026202514690367,2476177510334592010144664064320,116241895745,102822875458,301056917940763964056211783,2416744296976998214624686018889,5709682305685905030576451060872606052309700938,291385511383846930658562380,36750364204313750999374,20771653705709708026163038458679631,461828554846805749273661777,295010370147117758516138323,278084965896596592349352277,33650536567599694778710,31288614639056880046424,291386101679666085457367386,126291426936989628764777006963582243165,110339330398,102823137631,84567363937,116242747746,113023684963,110874038628,101210362213,308311653576219430940381543,1709784646780773366659653855012440492937577,113021522282,478750269027835068952154475,484784271504135513069195629,3723878398533872666537954611566,3819501137640591728,3070237586602510439716137668977,101211738483,309522350427382525748711796,309522350427380325113794934,2535609512110016986025940717946,2198811231504886504404969623931,162185370026511246986551563982979010940,113022505341,2535609513438380717716632736126,3783299521305122794240196153728,170161387127468202615645079795671437702,470287788290532664729211272,105505984905,3367337156862788469287586763149,470277161668759962972721550,67797605706495997883648211980384342418,84567036308,664302963572076130396118206641637491347862,3070244840157428127491185906071,2535602259293131225968621687193,302266286590364541470970267,2535609513438380735319826698652,2416744297419774144189433155997,309522645683402684265075102,170161387157170301077720826807322874271,24015571433298488652639064568369568,24015492190628864552925920927945121,85080896402656397139494066357909393829,105505788329,3723877189608053071708579172779,2535602258997929222622722920877,2535602258997929189632809669038,170161387157184808187556202357419348403,111948763572,301056475002715806500065718,309522645611327497235796408,309522645665370692764242361,309522645665357482517565882,2535609513290716715134036709824,1393962083753946968708041781145338560287171,37783526058004213338565,83493163470,3367337155829698741366790689231,3783299521305122734857978089936,170161387157150957083618987084844569041,284130628156466261864092114,25151445801896717317554086385226196,3525797111177821447951515521493,19473460629488236107154419025318358,114095002071,102820712921,2941500292524776632087035253212,102820975070,3080149578991026791500423827935,116242289120,295012731672674566863458785,3723878399419406515654096589282,83493294563,1881880445346907620353327534564,2535609513438380739706865816037,3733767407458171298338079642087,309522645665377284733538792,2535609513438380752900200042986,297430878405763610013012459,2535592586705838537842948084205,309522645665335495506235889,2535609513438380695726400180722,10304078169458791172989369094705651,114094805492,101209903605,2535609513881156618677163889145,1393962083591499482672335542959456404050429,20771713134083672434164164746613247]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5339655441226575066825609033941415196912755922243085845568394499130090091635780254638186954461377379201643509484404219706781289395705383067948687175647649614591525463088997065693038088726204853522823997676199189868369550910894404150615976557555487732928663819575777286880604922485315694990430255181523452508290334259145095485087825074220605747056501714441000535668375230833340286999831848651646266533581726003759585197854435283559566430316819413621924077326751538876819885432079234711555157075592947375662420784519294988747236361533949319039331725120381896908584606318896009062213450403275788027372780297688559893748468232727639112375401858768953553878355223999961737721886557062716904907000875797205737911473008057614404355052409509508710990670859544609577410464471832234670537486365959972497433474888630449575992714843811024693627006632530767377160220839167603119415709965059307909106684322052327216590539725203011603980749049908718649515045079539501974355986083150145950527505956374004486768278608431685046948842159931478358516082519276368764188760488638198583229800040170087337901972638874386233722946317498970040389912527707565915583453675579723485365857345869217286654054653293344963200893663067065573113917823105351329840041097373312331952579765231335371062391675790393506046152904760062428744579108774959507453989868843744674536242241604571331578229593764024370118244743570983720674418415825305975496074667657827937822109911864189638405347182036711170439053109499543192353096377843882142259815316415187131677143888288873618368269124711952190322486873654565409058569834933628115132851296844186521621964811412322062733711992993704556340308526196031054605409085684316592217108447012720561186583225001776261618280717070895244685949297608013253853442040370485392859790916807242679425431736053091121309079275096916247490564297762393929769618544801873189797709599843525986196149318029997445487213247396562653457670331481319430961738823203607573828851836432549256888215611543777106825816804298192620092873041084930433907897585574811001421370109876595791890145891024675122111780958412430928919916408274360786571343135307657142288469776364490445833422007491183189068868129463595291772598055453909018750593392211671836817310335573496527994371817804297722021215597634719468272794013268303446185299920388719969015508649960423523813961064329075906955023312030500218487244854487027588610004192584403934872978057935174727656417690771173300763060520024865365963627152983079172530698389732832646278442811511223247400518098593535839232505764725338063410780324242322689408455715964254657108728553076931467236193785572180210501693524718899710109919124191236062071332858661004903900821264601625160497513861421373209212779883445166535863811602624938475896731638551007062545227590565463478875505643089145507336196926960552807005179229624616473723867413860230685387664217263916199103689167154401530847016247583797284061407583742185232295587927642376308505196038477333627906873186437241400633540138816513285808555140064179461717562397997678283661693538558019755318417305768179892530359911088189876026886281231494374637306199284864677621334877822555433054977735169506783078257561410583079109592735230850814381841132932234561956358683343408969429932534302319638994560011293428536748496855201855703045513635811664917645325326659406619687846606612975961050138799941169096042331814688858022462887578641125994611993354449478888062233207664841266842674988982173135597243034419754263062037394815368724556858507407227702636130130289246783571200701033487334900401651232420819028413127970141534008253081650134914187582972334302414555164477404821884767760475820355413505387409114807177922012692706725913742511202684094260523469944563270475771282363441447290338642558121600066029127798481893743135444126660123727447797033472769047854315714445268440215764536187336077295774893610661682376066120019694409610188714550184263143322069611562269647996984493590938900476030359010734520407397382826804155761847374074615970070765425072705789113428207458872166032045869456983180445865572507335689490812041401601158700436089666614596649217967505713713743894046835168834334167935357498107125546871868410529771247410749334252884257378472998623461582894376263098439601683917850479040396677783005704735717106909195815486793112258826572352402720280582259319358643795935674149774783886108318838505528069914202468891595313774594)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20771713137710892578834817741558274,302266581756288516842918404,309522645611314291016176133,30992779768966474831232562157818379,16815420743458435572145318164672261282710884885,75729922594317519256485578309858745209281148339661022053995041,36602664210315653419555,24339961175909654795021939850646053,23204007592449161826801109162201638,25475914766626949163754738743677480,101212262953,3070237586602492414317411734060,23041728504950476403144989771960878,29856974740725743986936139547644463,696982703330798953933988280747377105998388,3109780340941191454815375233589,25151356598886822673028006196384310,308312391481982579375968823,70456386216624323759461067773664432699,23041728506159402222755218484400700,111946928701,115170382398,461828554846790351815905856,30992789678531565930422283925426753,3783298311641415349487571767874,116242420291,101210493508,479948568225676996370371142,479958604479581744309408328,70457359891139638563532955323616924235,268405146651481279625531980,115168023117,696982703006230821012279327862065770959439,24339961175909507221069350174233168,3080141115182015798610119889489,24015403004544226530929624579445331,25475914766627096899847914417197652,3733752895034952956850417570389,84567102039,3733752895034952956850416652888,22717170333583424789525594194350681,3783299521304960605267365433947,25151445798269497118827035401425501,2416735828444972180940004954718,114097164895,31073919316944844212372974356173409,115168154211,3119720129029576518541408604773,4129908222390964493305439720040,2535602259293131190784249074281,2416686261896018090199500362347,5709649635920062280498360496188272608982209133,83492639342,3723877189608053071699988222575,101209379440,276870283918123871910335089,3723878398533908723922275439219,3723878398533908688737902826101,116242879096,25475914766626949163759140548285049,3733780710070000138483015848570,22717170333583424735482398665904763,3080101211478870072072065389180,84566512254,4129898543899848922489097163392,3783299521305122776637540635269,3783299521305122741453168022150,25475914764209097614608468057952904,24015403004544226548948421135438473,23041728506161468258095874416710282,375985080566203897487364750,3367345621852282965716307153551,295012141268764605510226577,31289353326164871647890,3109780340941191465814249509523,22717170333585490824875045145940628,111947453077,298640689452888005488022166,162184964378319173067663356096038965911,2535602259293131225967816381080,113021063833,374776154674522877107835547,3070166259093691429063660081820,257527470516024240295744161,4209121870120538982411681272482,2476177510334501825987165655715,3723878398533818651929728488102,114094019239,113020539560,302259497341767517918794409,251480184924657298249781930,30506011840789780320504639868670635,2416716485041508486718147039916,29856974723799011120428926998319790,37339633152170875228848,24015571418791378817272311907095218,24015403004543193405155310282773171,3723878399419406482655862362804,3109852876785534289526578057910,162184314905398927747515689559831188154,29856974723800044570495402229895867,4209129124560900398920001327804,3793181271361012626553895588541,116241765054,295005647150034184015811263,23041728506159402222755220095013568,3070273863969513885511768937153,163514598081719703039442622885966910148,2505885652983098064117668385477,111949288134,1328619227943772039965092543113991909184201,374784861591768861665694411,3070233959382329738058779628236,3624823851101936661010415194829,374784271350003903954096847,658865096222756314780510634852445407810262,9612955464063916838501131592525276676139279777032563299037,3783299521305122770042350179038,232141207274246138462376671,454574999821002989960434401,379620269776376397172642531,696978714916565614411619260651752140182253,114096771824,232140618113349487755760369,28337117550869238256371,302267467254038449236808437,4576057476125528823,295011108088938300936131320,29856974733472189105270564448539385,127895220419994674564521869248765150071068923040506,1065678039078857287007594720008810947028783441850045180,35420667275173707649790,36601258895891119215360,2270441056083287990353557031297974744519429,23909772878986988360459,32321614270791040504589,232139437269527187454071566,3109852876342722328979213030160,3793203037191682791817545257747,270826244341085788651361044,37486702611429177889558,470287197922664710911759128,276872350151616307126080284,696978715322154376894088127588318923494174,10385851581424081578169382155883299,22717170333583424789525594193957668,30506011840789780536690616122512165,30507259758095331026126583596061478,232141208409159846461412137,374785156793719442012574507,2466254643221995685269370573612,468280382616925646485327670351186534470446,2515763782460643948986347033392,2515784337298990773607721866033,2377097571032919215550838608690,2515784337298918632445968388915,2515783127635229254868411618100,2377133843235266664079709705013,301058983453634264909746998,308312538371322039957984055,278084522940520851268703032,2377115705658155273135950140217,2218658173032152683010557219642,2466258271770738362762127217467,170161387157173928150219507070226404156,2218641246004390540363750708029,2278072040624667082946726859582,1393962083591539106426622977869333481395007,1393962083348219515827364241484561250259776,11419337388781563623402488367961276073243579201,1393962083591380623504045267594238228435778,2387030107042468368978693591877,391706724409732243803738950,3644650234838908650420291539784,188758245818256041771140290495912907594,32174472690159777059659,30108185147923100734284,32173968282603196322637,32174472685761461818190,27451601799733551108943,34535655966782998516560,33945288098829181195089,34535439789602838221650,27451890065298370401107,34535655962384952005460,29517817271173190390613,31584104809011551474518,29517817271175069602647,29517817253581004346200,30108185147923906335577,31584104822205691007834,33945288085635041661787,295009336624982708357534556,406215605132538870822867805,442485446296811935570006878,360275538129070279925764959,442483380261475680100225888,336094069753274360757031777,319167042135229309839872866,442485446314837330271343459,355439244482743809409618788,423142632894712303955415909,423138205676134613663028070,308303831273901293110203239,253902021312832249476518760,406215605402765844656952169,406213243949297436000260970,411052636774753270960886635,162185370026511245363111953920644092789,3070244848864345375677988148086,1257819624170995367112986006391,3723878398533872686328894493560,84415795567524424396280674722102875002,67796956609947007405797159546214552443,454574852247050402700891005,493256788495342665231176574,4119990192014934616617689289599,493257378863210619048629120,4278468278593876283036271448961,4278463445251997265129083442050,4090253029095270880087980479364,4090296556919147956344774660998,4090301392622498481251604566920,4209143638755366494641562391434,115168220043,4248692427096181505826641580941,4248709354123799555275068380047,4248752881947676631531862561681,4129850183324784999436325655443,4129898548622791936488379913109,4129915477421837873158001595287,113023030168,4169464264581917168233097630618,104430277531,104433423260,475112864947218479671546782,475123491568991181428036512,106579530657,107653665698,107654648739,484794307758040261008233381,484794898125908214825685927,108727407528,109799248809,109798986666,282920816586847326348252075,282920816586847324200768428,282920816586847320442672045,282920816586847328495735726,282920816586847322590155695,282920816586847323127026608,282920816586847330643219377,282920816586847320979542962,2515777080644479565913584047029,2317687329479453365614562579382,2377127796244516975121124037559,34536232493511633540024,30255578934535570723769,34682797512225863111610,4863988760683451325,4863953572553266112,4863988756925354947,28337045488880106607558,28337333719256258319305,2535609513881066581883486081994,36602663928806581244875,295010370147117766032331724,20284796639806441709977091107197904,423138205676125801732084689,1267804147680352996499180032979,2505885652097600298778958631892,295012731564541987458782165,19797969280834683930549271726265302,1901686277344567759719668061146,2198793095403964970727503336411,295012731618624756815860703,3723878398533530386369204687840,3070237586602510439716138193889,232140618563834795087664099,2099778444294981667034041947109,302264663006639271734514664,2060145022143449308805405610985,2436534410725430145565474788331,3819512132756706285,2416735833167861145145346495470,2525695107773648276458404778991,2416739461273719756116578145264,2476144861072528324441068770290,2317670402747001198388252251123,1225164080801683048971092456887859493737461,391677093220435877737530907050649308418701441607085772069587129337,276877515438073544204882938,2525699944067294602927847085051,155537688445777277531608459808732091389,302267467019816075650634751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 153631742624499430249640847103194948099799064207616909777553943147839985387977528842612476462815843113189975935371496539351749638295677452783442862860102554143109948844435556787099523677221314130426986444238432957731636981891823895941699391177359550609969117704338510029671401674088671155954514334265030429811335407292480217505544689131967275666599426136990577425753243229263534552155040972858346895381093474130601168629627640051347944260462902056247741298924610459123252122053643952976001187309809862928086082004162680219794515570780676841741908094621039799056970112996608414399640582487607882588823354340422131180563913808989676006290236736740949620755732666581135288924823474745045021597410360477776461491239023118481465987654394522414863914815072255647355360149618219375778613970637917682260598927606724490645561296485824018957401989863264361156956030171967883369235535022911105456289580888617387945082472978111251789185646879391673324880165200549543906772633847059565889093305865176817704640677666351739343645345345844026302855278405144752723153286815251311286327048781618720209052099262267265542060435930374672109554081453246531771187465303652574307273183092391312961899987314912191783288327893807500917174013388102272736742848242390531382975623638647263582852530655866325880915571919695967504272887675106783707163697754842620125758411980142555649103270080623768500042753232670476101416509094868608700456411921305238588530125863082842353193829230432414409148134950558349281805680466785514557836131952579347191699367741853801069646718947953887722278523066724884608190624592751054892415970503677192316547177748986562244831160941916526765623718778655984580117180890410154520969448603820390643175556269630107810552062800526882214255572648759992031320716329487517093058715324030387878977260981697086702461280482811174660514366065991017368729207282598825789190754658982434273666732959694133321635915520743041856366276190696111419006347148292272385366649720443132976663810338214982832010660832741420076071659513230911548240807456166657768293523359326741473345657489876107831919663679642412473410551543455951378516951292642946971175565842308880312279614523667208524458189532293975595205654253305142534933602505155354097188789948777339468714739511733771528677703917753453231517295129705444166019208520114625090364047349343418699429008742333871024087098382113457966399869793261572841115621071424536626775990763835820481125009740073524660511133709808288006601702564864449179267683867484191072706550127547750243853721040780891268976100714258096148456566750972709967216226281280976301985784954992455480712405614354193128795701603455921375662765861225854165662971570599173181638280295545365678210616024946768822893077014648000470648029366823210275307300109677560827001881989982941920167148630480353841376922986909536488053001374103884863260726291632514426811203087318537569230612040127107677709615255821465911091272553947910234342490822840699362731826438964633687799435573848637561300083910141593083733654969871551079513157389461081228269799252080406711105764247862911384125737019628952023893900346770872633771486551118211887314222505290879852259689792645515422540237152147947350404323542701305922344551715468379498419013930690652360496798755519806174693993284717701832582254022263936430998597780022346622178352270398501917855024685519204933049508632328570402032418816653810608568298751113788018437758299315585546047973436810055917517460259076742390945461398961171672623508090875812177511788513598852190611845814411334777771718589720221138373297700554607103251385436252548442749387392498944781946423445366442528137119514039184711476264247350186106093064392288730992417139210400854946422343485633852067119122538271358204643184726170631266050187317837234072734123420144507167106945437281330785378637478459357503199644130997993458903756133489360100026820942901270416092732230320072302122803036409778863685576360052811433404690485894843063571054498390219202544484096395912916093201567988984223891929440721995912416136631212239265911044226950781250748918121321053294312)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [26861594155954623845377,47812145168510238981632190802081214406579765821177461871744002,664272391165903886098524722651838063973384,279812878904908069674180437794372588558,2416739461273719753907621893137,696978715322273227600782983254887592301587,2060145022143431263619228374036,156867889997223168684656616128699700246,2476109802223759500195002422296,308312391481982578569745433,3070273862641348312204681221146,264782796933714012697236508,303476393019605481078002717,308303831273901288814613534,34978161647371867460639,2238410805652345438235759318049,295012731564508993519981602,3109912123005168592740819735587,2466254644403037751711425893413,411048357058066173695497255,166172485670591416561234960056685761578,10081102089498557185378438078499934931316118572,2228558066273847025726294823981,37783526057995620291630,101211870255,170161873954818711302031084893849523252,25151386309447765522154606459917365,2218658173032206726206085665850,3723878398533656513547049145403,24015571418791378763220315990955069,24339961177118137820708011818652735,2416745504574418062178744144960,2416730997464582686614689027137,3842681951956134581177951196226,3109856503120181183861853426755,29856974723800044570495395517994052,2218658173474874540779586458693,2971262829455368706821523379270,3921925832277013384419533460552,286549955535177423356171338,30586903770529177222913835043853388,27585225980556892053241344731944013,10304672454428764718536550725424206,27451601799733551273039,122302606976214152304122268360259015761,11419359166853939276727490160867739096764650581,309522645737434884141356121,3109858921414632362678089487450,309522645611320897482626141,4107742508908418142,295011108088942715088802912,2218658173031756291474678879330,2535609509748491449034037269604,303476393019612087006139493,295012731672674566862410855,2535592584787124932802786137192,19797969280834683930478898686628969,295010370201160965587342442,2416735833905839001066553906284,1328615238961551985241418645183443440243821,309522645467177112707241070,164844069486232948137899918192171684976,15578742729772703643040896451089524,298640689741153570307314805,10884048717309547152757959446569460772217295991,295012731618624760842425464,11419293828651806578139780986464561771097101435,35126023839124121130110,32764840562511371801728,309522645611320887280112769,29518339723916216669314,2535592586705766480249178592387,295010370201167567220511876,295012878904311796973835398,309522645467170511610942599,309522645467163914541175944,208699099416401250836962598248718177417,295010370129103360006689931,309522645683378491520423052,193451598171349688572155021,28042438110221288936594,1361287663909043520254777381361671472125076,696978715159984189434856885181354175927447,14929656121781454110424799922885787,295009779797246610753623197,3733781917667420008022474757279,309522645683378489909810337,295009779833293012843762850,67797605706495997293460516603259196580,2218641245414040686809516610725,206045917742718942024021449646495732902,1328615239529489181629569740785372501120167,2416735833167915194936870966440,309518217906306064357266602,461828554846816746537981100,1393965405119936693077053932990426079302831,29856974740725743986936139279144112,3496049064678757844437633864883,169496692059368127202193871770322343092,4209143638755366494642367698101,30506001937269466199600823354561718,24339961175909212001093382643946679,301058541308287839143498944,28883300220580402643788181124977857,2535573241236033231802486789314,2466275195846841309632995005637,34093618750726335108298,2505892906980791652855664481483,170161711735163218228666941607145116877,454574999820996384031806671,170161387157184804940532860442506171602,461828407020607583086941395,273244834714925284021343444,2218658173032098639815028774102,1377629194593401295419422310638198220526808,2080011867345974132072969990744461946950874,37634727000958949561564,2535602259293131164395970008285,32617194547928806298846,305892768649057679571948768,305892768721132865795921122,257529537037775644066321636,2416735832577565334785567102181,30992779768966032109407788947412199,85080571794990405781694210867874370796,2278081712621519810338830161133,1393956101173092447338212755824855945843953,1393949454384046702459657943529086190097650,20365421138231644363140675460994294,5620305079047159135321445132250311042361595130,23204334450932379557535878146888956,74445774203715787254945616538280203517,3783433726238289540885537297663,93547479481516041509971504083210214746224601339137,2535609513438380730910772794626,1393962083591380623504045772008391610209539,696982703330798934589699265315005591983364,32617663014660034663685,374785156793719442013099271,2535592586410672580881959851272,3070240004454149668973682398473,1383073708244919693518825412260563230987532,11419359166853939405487761356382663236370044173,2535607095586705448665343497486,24339485793635942417321298967958799,24339485792427016597706669793252624,20771653705709708188323414859715858,2377133843235320707275238151444,9817280530721006149050889617052949,36602664199287515419927,232139437269527187453941016,658843159579349969531205120253056537892124,577178715886279451109385750502753301632286,19797493857452180447155474391045410,1393961417436008766705761641601685162562851,85080896402679367025142574303210149159,295012141268764590743917864,631635859755516942799583184777927449515307,2387036148129485328603557598508,137394981068106678619767303245672743531321668965677,3119763660248158914107237438766,422248705955121,305893801954896804196717875,229723357652873638582654265,32617194543530491057466,170161711735163212030488837863302501693,3070233959825051595825124316478,309522350427382521722148159,1901671769201714720458137408833,2060145022143431281212756727106,295005647150023188899534148,2535609513438380704522493203781,2416735833167915194939288622407,305895130138592277502956872,2535609513438380717724418381129,2535609513881012525482542339407,1393954107331098769964994128340561229256021,2535609512847994848568916415830,19554233678300153756698561294374231,3070244839271966386558696985944,23041778062448813709110373809427801,232139585672315835429426522,23041728506159402168703226862933340,2436557382677474330519436203357,1546370692859918862853756888927043240727902,3819512132757787999,479958309151519384916858208,2535592584787124941598610724194,2535592584787088910602568504675,2476149696628070683185024570725,9087618902005669670419954672145767,302264220284781517201020264,2228552017806835285576793920874,2535607095438789189509510108524,2535573241236087292592080786797,305893211515041631793321327,34979170576848733148528,1393946130908349612467946705881550094341489,3644748157830297450792443450738,272040631477986096472167798,2466271569364566459110237279608,11419364598742845947864640156965162319815382395,307102579966384845933778302,20771693319789193838515605217482115,91545703812,302267762492004611255801221,615300976753017211059428764651775691265415,30992779768966032055331598674662792,305894244658814946071385481,2515783127635283298063940064650,1393966071762413254568725784189608730301836,170161387176995477069626962895728022928,3070166259093691409269766526353,374785747035484401603122578,295005647204103770776638867,295010370201167567222085012,17688162846152130068757161623688598,74445774203715786664649797383481398680,2505882017350193135371082405274,301058540515579529613907355,284125314881608709078586780,550804898609266247932789832295062168526313796029453730,2416730997464582618444968105379,3723878398533872664338930374053,34805427028982903952681496392340902,309522350427380325114844584,67797524626382444011397843746247808426,3367337155682124784364033807788,2505882025615091126907235734958,3070196483124643542324197758384,24015373314535170207209913720804786,3723878398533818623342425707955,34978125583382422361524,4129908220029492986305797821877,30507259758094297918360070739727798,478752777568851908727477689,34388009943404070901178,162184964348604985494857252019271505339,149555675508627120747522684244203804094,2535602259293131190783443768767,2535609513438380711118757664192,1355847134777367443422545915224913008924097,3644650234838800546445638768067,10304058361208794047365393947497927,4090256657200949340478120760778,4090301392622498481252409873867,30506011840789780536712614140745164,3208861485036234814373688153550,8337122987065711436386981301919025555720156362678714111442,76513318355,22717170333585490806856248589948372,196735561181581219042491285537764316630,3723878398533818590357076350424,3723878398533872664346716018138,253907698650631610280138872415893886429,1017715208382050300251315152331098527013199878228743650,4549776740750834836536948293493531763521230308,295011697808224143180666341,2416735828444972180931950581222,33507352825232333363208535753201127,25475914764209097524518883861435881,307095494705136548119057898,10323243193606833109676427832760061685030465207014581933548,3882326258719940343936451810798,305893211316826068484101616,32616690140372225660402,5709682301696517132684382637595283649372755448,35422018535405181605370,78432889818080562102233055728447395324,30698553024673011176958,2505892904176652344478271346175]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 220763700352363886466049567937407481355632837144268008709479575332056818977092330891946357626975801860148493621984207937920469106681175495738391790538031660068401018112826367768903590097157584993420823543412310799658616498987594275712941268144663521860873433111918182759231256520488116682044226634633785504048455208109561243098236926298649511213748885510501267170270741140851641318595521835599338812022923812004662312045377668192323827286241288847504688471761546321100169206810529970339890586266314963171335624270209059967509600620344955699194816857105048996498888228602703401169120199893470574529142134255904023978957079689624909165713160153072934406523673362581718389212086172740658740367864084106622554255425668015748489649479397085614126029530965682648802776108799566972540616472226960971944938693206722218760566963091091971053429514647293096019957335415537834834933935373476070161265108016567754108921289178044737768607447358488596699009988443549353559512049322134217580628330370633983593718409496401610401045772580436996826956868098817708287064905554770312253737882603849346132639820738876063022723322913615121304644000126416378913116038434726504806911190431504719595769002379083874178344366393948684445582687258970445036097737535519496574016950662034569421428221147480945135168445759896974350774697590839061601806988732231627937121315883871544565302701337083514312604740524988683842445040645238095859974936264545604455025459039009344035687343804948043604039965580141987380272199277329336781538971628927535693608726395831900798737476449030226788041731176710212964633754520492726971476616636251640892528080866771389026650022707182862470889837090088105537393681411020133187523395791973257856498062840987944660571370661349877672579335528287183656632650801923259652394804003754876665780862047341929570400787372511859004492356685985352742604848889556450899018429119925165936463612934449424751885369621360258307758189181115807595529471064533653746201544536753874448888608959106554978877902930469666058995840281825768763174915635177804870969058281507306748352371149728043333686214675386703000462766979785078555641359301783418733636448806407244000191342863813570436726514120228974713830421271472895073509650675922488754092483445086650213353106574721820724294147540665187734358788808797849222606193337042651165612550560752585995330793571979296526239104592064304084726289699824189151428812882821587360624037058781885543925850330477864209300699223020781916860747952260665116077622761644821481469940637997891041472316720851273579207370501374551559267867610796981075633411415819750330908441996122053587428272725237872658219461062093373912011000856595098457379536650959271677905306131554846956749732925989920335756522074570645537769733495096805537701697182856291344297565992384319733941577286510680403820682576887453747414594235694330484370398099492023351806872942243256445488123617526478575095041839926651408790176530004577487504492747262255009569761877730691518014323572674004102329183169034891556555373325164413745250266212136976131452315006254620927542279274881580178166154857813596410993014412915381540958604696434589302104399012115513713288346582105973722138909492180096285955028808261831972419102119060550276811156713812309406234384556587057940739236087813489687954778951194857323806788225870046065750277528475311502634115959856025431298999991659081275064174663358301741330582344307177202397065703294567029407040523544268422365179181830649164808041079993022192125811760435897575966785041166168550280274189816803411620318938924347537371041383795424928324008243328726959699242400071694491792726815728707689889852348151329937224044047152624227857015644070525367080557785693713969166695108659963633387213427891002008693621108358694990085516493629101881792311455768998971838847900818105418302294365039575518253687944204223899045985368008398439217016706590389809797033373406715380734748996370217910363164653035606692200116183353178301848671531305854)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2307798318193863412611398243840,3549205980934084097,51652612997558112589314,1901694739825431200302222022149,37783526058003408852486,305894244640820347361170951,295009336624976106724365833,2188930684471101420049669297675,309522350427347328490444300,305894244658814945802753549,37045295993893917234704,47815762257045511869970,19960278086147424687383575307228691,442483380261466868974720532,308308554216915279507199509,379621155166037737070302742,264782501767774642820322839,170161711675730000886576445972147082779,170161387157150955017529607630085953052,2535609513881102575493447620125,272040041236183747312162334,309522645611327484350404127,309522645521233511772427808,499298908349725261288805921,454574999820965605759784482,3109852876490368361153159927331,2931588307957733810748174931492,3525793483957514632296224036389,20690504260255653730342107614418470,3723877189607999037300553324071,1109328479248702872074074789417,3723878398533908750318340183594,4090256657200985369275139724844,19797890003100454939208970683389485,23041778053986333224013949181924910,10385792168770284481460194453001776,9087618921352024811390322480584241,85080896363065285472934564519535351346,85080409535713575534448336886492698163,85080409565416877166995646704291878452,166172810535768285987940306368754325045,85080409565427757499354152972433266230,253907698650631607918955630976775788087,80425190378337409663526048580602992184,57163132643667681455728475384666265145,70456386216586847059251190246918002234,2052663664323876836022251746954880496637499,555392668548685893131951695983097139041852,15612209523925131172426983630989572082039035453,128617809089700860333219428829049656055407378110018,124232813523199499542396869181042300533244967458371,1017711554404873293105251045721857102048736365873600068,9244375313765968602896380110397918853172734368122965005893,305892915610443749014705734,37339633152170874705481,276871612173775768615229003,20528215209993975317429251595048527,2416744297419774144188359546448,2505877188731221047675273090644,10884048715314325628384766451984207245547148885,29856974723800044516414816594990680,2228535090779325331316591236698,2060175243075204254112929945179,2228535088418015971499210839644,101210035809,2535607094701117628939157509730,2505892904176598281485359748708,2535607095586705494857716995685,305886274782577214113617510,2535609513881102575485661976170,32174472685761461982828,2060180080992452322434877003374,1393962083591568830286930578492757469304451,3109858921414614328486222698116,2535602258997767112822782465669,149555107502112133697378280161702844052,3109858921414632362678088963740,1388501611495893949047957630144004122777256,149556162444942948226234209606048028330,3437771711310319873229548108679814701651705673963084981621851567429304,1355847131207257254439991392606333849048780,3451289535065412067447621013199999695675561325740370695752818497591084,82219012864281982376934058461903703322389391611696,232141209219807778851166001,281713808976377404467910501,93546408958611626311705137226281027741812124555114,2416730997464690779602815686507,5068886335094622211374066260208726301335789211549141476962077050115959,162184964378319173952674655696291108728,125837593329578939537732474552586740158741807041974250140837006302063756006017669373269997,15543233674763208650433642139780339929112539934041148459101432167627760237024858380286,309522350535486509254875135]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 925037582455838397461160488957036359061271138703476121310094519562670806462464622429828294603616825940079825052781326551398025804710594510461283878077223663393058382568103461541482670571126669496398275320781705013162438807317753577467641409230692682431231734697478329124047098015508039678262999570795741877986156935847632258251117273784503768591040242475738037335088965063040403875778203692072675406582094684998264562683260323302419701343397282211045717627196986575158056776620339570351870643774522076933382353556061791461678378199664951321678653223929075025541698861808112783980181705787956518430811206064251923627917030538757412597124856788652078773786708005298634275318536107064008070290867104474136600546159016296794275168584236537947360897184008373990752641877503081087906034737518198846049977838766591076239736180399172870412982290730825022345630373184920247867054801874395769725612926474057576204744775129008698650479717204017584533164695789818935387271910834396554968621579203749747040487541552631916002629380511935895370950467790621077958513840069858593423589729052925972742612527215744796582845448709100066450456273365965585349415277563728450493212466930657461949882634005044606243378355956405901038481697850692243218277527383488568600891279567152629874184234368465272229028008478515704538080762685800393647393199761913103496422804814035347107027014967053183313890845228782810517099212269845346961726107002164193964844635099146002903106472638886157730582245474534085466592327587910763118859530505742245792929630281033466841609160947059415109030778302639328392887011939993199174926613472379331242854974393428731043836652134098681759592492416994917503231553861582094828647333677859578538495351956748879440565514016571146699075641239489746988138217836964716081707860640552862917001489565221913423837925197846562369766674010927123701132188770018031215714139525728765707747574910184074923328132312596103786957396557129312798609592468523709852969386265976385205486051878806303969730571421546398797128825557295802110313591258363910824810061467059193762106681430361776789975968895921857834197524450849178497743253731761819196789348800027495582955972447359814316318892444805448642761465466141996228946662756306084476911107456655758090857926271947372853851219990214957988821693488610344189771351255755027278877782291249374927837127252567558468775964040089132934785602360385157337478763677064929234869511609893085710209364378122177865172914729299072473695565944521773244832704018969113261415691418628731670325800328669509017408042180927041931731254113941142146326381066650956976577638668643691003702080985391359002156783994649280470090762431399335747123089404814189808139552312410985779126147832489665224808016017478821818053315113344016095154848427001975850773721678155034020540598563425523890008913493241960073295551762028741129430034300061146409570516834288742706999215637484484348567034280621266638535854632339708585834619686661664628475837500222463719158783744748258925442236708652129520641561261892038004229458430993040758516489039268428442851195016363177390369263900464484143342559168229195714814723965944523460061464869800039368934862982366881217963665111282620399261161809313413769424372255970)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2476167837747515523381427542187,51428221688649238160918622691797759391552924580020136037849589,295005056854228226041059830,3070244840157428127491186432503,2535592584787124932802786138616,150907894869622587603185731867889738111368883313147,3109858921414632362679431141884,37340497948865331534333,1377625206260357015430742648150648764242431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 46303477948537857413810777032262976408027355785295984335201962957361264807313995968682617773689420093767220335381585610719585324501563269125191972877335579251258632071553786853017233115347937418004876743491808160568665578920170791274903732104664432478845680571719965019559952000234394814772471555091534721702677868368931791722675120440490994769242334860876102611796049362779911827792354130506915764624649991421588620142463811832455367149279389820969249774364643582194309233989567522982417248236467240203608907550514905535994151633519845439216210521773338794386858469736451299822971871549531692436815172204877394820918345989595020281527574712978689653056237386922531071044268666425833428298439789845971351402709945573759909084613326288483077538723935454705079615597105297714177246528305177142462911879627852091985377945255152256627241298111096075288465157819427167721772222257602311129647409082376098316710278421294442362016775232426277442418946693583912072987717827105620418730106929949869647857371815814736457850832716715771556661899987847098366894039781265026410450150692106095590087881270177958657256579709542519976411378827250306172671057704893496240745170894155134590014016603876180618737410518737475471022821447426121276118576768145505709105669388462615183548033857965693951476252181313571676036791045896744653487496803950587432873808272312429857455500209375010812510229436881526037610022809357479553880034725557174382306785018448762644830843881921513137512036158884066117996101609007985253540472781567511600939023572307930968985759040134565881283965112671717483618906831283846785115891598799358431906985062291771961733018821343972034723528491334212877405991509665464835837128432841188678130888039658909416277408038124358169328211992204644753791968227869410773337072722374630626565560958995776898466071032915074306263711407795147085126113207716647132064837146623304438871249049953638520915979641167379926787502523163306858013426727651682931872761849658877378494440838514716085591176479509113919295149160268804383365604065471409780586050838383350544435061258923761106799066447259967587016728959141480593830012256688994230747493610553979632750500675900787065687356798632284511781718660642520225697588788171752393624065275003463533349111575617719529944294956563421222469799291434280154817177848943886482413238834635798166102217572747659679149384364130927892209189403889496296078954487017448196925532986540823887505748611959523832995278742396235283222191006629968318895983662301383218809401832410790540987232505759612049634366142923488640844869295885575598176670031306061793968565409241481327888106434122456794287558150550517433074605863681610535284008180063071168668314818907653411239941326810971493872190457648813659708755322863848701617575860160860688116427079416144705126600427626426818553)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1377625206260307497829171232939652799273472,2535602258997767060046224333315,430393531643407235837729285,19797890041790804217986280237177352,2476177510334213595615309437449,34536502762275232356874,3070233967941727076852239112715,5709649635919088655512741982900857830319364621,2416740668871193653455987448334,374785747035486605189782032,10385851610443466391306522017339924,461828554846755158048348694,691528875508913310793031386910261880494618,2535607095586705459669049940507,1822466577016127052733388954140,2525695107773648283055474547229,2525695110135119790055116446238,10385851611655196043942966307625503,3783299521305050719057461844513,37340209683300512242211,309522350427345135909870117,3783298310312817347042902776359,299849025319003227543575080,1306833179064279535551787825961109169379883,23041778062448813961316353404705325,309522645611292308568742446,309522350535486500937538096,232139437521728770345245233,379621450331966117467986482,24339485790008722218605243905120819,309522645665377289028508212,1355847134777387254089951940153198919031350,295005647258153567937763895,309522645737434879845341752,37488252056408373107261,2505877187107439153046144162367,307102579966246305322244673,206050461398655715811387715161016572483,290175847027696876595223109,1230603282409491843918266367004386586008134,20203696714369596246749858442811977,2307781386147956292213910673995,19554580372846190014905901355571789,2416750342639168027692938598991,19960089892662723320120210279307858,2535609513438380717723344640595,2535609513881066581882411850326,170161387157173929478655296354956352088,1709784646780773366659653854970655560997466,2535573241236087292604965689947,696982703330798950301011905231397888137821,305885831898583260891945569,83492837994,11419359170842272013959659634659559174586767979,1393966071762502398335942136902668232170098,170161873994436420517592073447528209012,2535602259293131225980702825077,309522645521213707139390070,4248721444857789279455200811639,2535607095586705483859917183609,2535607095586705459667439327866,170161387157184804940478817246977727099,2535609513881156653861535980156,2416735827854622320786284354173,212796772756637965832395390,2505894110002878450161994766976,229721881895328937474759297,2080055731869835063319260601358853244459650,170161711675732424937006255334353803907,461828554846766162560096901,85080896392761338715454327031082392199,696982702600533162111968560114199327709836,1377629194593401302673419950183742298004109,23285474029140240649479316111661713,3070244840157428127488770415251,1377607923699847395715645959524531767876248,3793190942324991818599868177049,19797969280835569518415182232165018,29856974723799454220641849069542044,2535609513881102575481635445405,3070237586159788581946303748766,7601540085918316944759636296580810372331460348137475087009,3109815400085126236027799542434,3109815400085126236027799640739,1393966072005891313579762181990035247602340,10304058361208794047365393947597477,24015403058946036005546125238114983,3525789855851890215112350800554,24015403058946036131662312263228075,8564063334952213800136677870360157295491619502,34683914569881133914799,33183923690242615170442493933329074,3783299521305122741461758974644,85080896402679366139698865363563616949,3377206820907361338047317940918,295010370147117773816502971,284459821729836256161151891792464779966,2535602256193555731454431828673,2535573241236033247210413988546,11419337386788614432134644633703704642472385223,19797969284462789789188843414657736,3723878398533530359980925164233,28883349732136901950712539292801739,309522645683396082897754828,28042221911050895465166,85080409565427757056632295203404028623,3783299521305104727055732284113,1257893376614985299336512183000,1393965406418209002295562893294806182664921,22717170368644487329777069427563226,696982703330798934589404045295049543490267,299841940742086534714661600,170161711675732418738107571227389336314,1045415228786829455761797949068030960081659,1045415228137732917650324074786775141325564,75731663524217719672497119274487340461822808748589907410361085,3892315606715947087957032311550,3852701525458814919160260336383,3971543769230211425550576261888,4040868417629307667988055333633,3922026173857911161597739408130,3971543775429326372593704377091,3852701531657929866203388451588,3892315612915062035000160426757,4050771931744475763144120212230,3931929687973079256753804286727,32129238419872409224308235301198600,1045417887567339584087673761923824240171785,8564172228633103999424672596437389975788591883,1045404594313766638323340970448673308809996,127614975214273275823576868114226682637,15577999904083731588509743625509646,1053660842088895054864968653201357962073222691227376399,1045417888541014099398050326985730058033936,3922026176366452178438856743697,8337350466872558716764393869352979835125390728085119310610,1045415228705749342203498732358870035995411,8564041548904308061391455853815049676640099092,84569822758661237466739299577285599830580693495628966721526549,1017742977359196276095158683247372732075721683496016662,38569651993258405504640834922487702456101605347143647639051053,164844069010805937528557847453176011566,1350402613336522240233946066489203585358641,1045404594313687399278428258183578378345267,84415795567524424396280674721834375988,295009779797226828402891574,1901694739825431200318865021751,232140471368281353145555774,166171430985292026674336877205701434178,4090307441384135643054328453962,1377628529978967590031394409830323271801676,21156353388897660182943585050007735111437825403363772714101849801229716974578708013773877444720441734731073387995705549691903]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1667898059954444742647927788208925278065969847493768486524971160540800209934485955961817477924520607881820600112415827902618399022965572247984678720258210732234553280618864965719394252261765814931040378400489482853899288213402695514643860523506564777584456580620312762193458330708628955000854610072834669333800548835689158256017323374746264698009404999061465682839008510023581529962615599532489403587596211345719553177090668323073590814543733427177069425093547706852860912211190678019392103081258693883282366710689345185631077624006422226666164871971115123738228512947068902205899573451974827496506833149976713231603793905853437267799129251462497961933343477468348094613732581825919555406002808999088036903179074037529658382223866426175534078468892791338596488890088235913653374284833395487420777951425861625900799200878892073807229620650080432683512658139692632698063817148778638575422036715520634775343336821964128267307960724070670039073970254633050120867190803809210397928582500602848896666698742003757134460411671596797950679834279050897306794975971067573154321995001066683282689632680344089542516038972652946501298543053492433297317013823414504004320887898865468792090669886317428797601343330369185209639716525381738935904239364873195858599818998109283323316257266651830673875979616321808151816305198696528329611765300166766181062102538173131038480041132502995364900163612395120745689583030227968145627747703283174372605520225997257933940979479564705269579932782423701611773163882003084056834396116334577329078811883456115980597620466970750911464277901062112826772411697971308787259842348912647125541996751319690669880355198021338479876348806115606230288915135237155840975598163110599559866262964234063350129565653147359504789147925894065764905611902727734693145697270290281223273397241394774005096174424921947480170809881009506389385004638610490690061893876009105338001764065743008750569061285112936564644760517242296287350667462694852182727431998090678337197482305087074534885444282119237435964762857677210606372053341691282124307267679059893222977472331447500627479429620120748873423625502887088643520574717545790629306068399948010204406248307105207884986727776639292218659910843984657462797162226711508641175792483739435132513950228743584832545698774436330771486331518474839163689908115866623729488811446746046605867264160197544257101057389094188493066965100444440093455122231184957413098499996086556305061214580683548262511229027989579525879066763560771186191385361070003522478805644782691042421583027345708800285118346053574438524294751416557199507416493550514987412685852540135972484780846145244242829352106152749261833212686778947996920061948857302742536638276951511580207991686829164585094767033391713729077008857660818786954683273341591823130681706624769403822181501396845746783143774324359333576583083262779873979305364554610165921778955485073636568189823696565774431219530299721390204109629784800336482428723304871558638628369082971119484287452588627144542486855347176520084927192523441385741931355862493936383971870361171602696743445437067106078687778058975082507178949246783111438004057171914686750947046489981031023323443874464577930905337399554548785783395844101765235836517445718425561105656091572076239446706590766706385811211232409996875064954578449304298185747081186895168966556175107298494344460724310267735150035171586747125969546738248359464825198772247520995771462449067251706190125084)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8564177683784798918624673400602329491743906840,302266581756288501004999705,3723877189607782855722345995290,24015492194255641885658020816919588,290170533230531735378205734,10385792183279755500077183667575847,411048357058066157857315881,3367337155829698736953710189611,70156806839923882990356292790821387282036249730094,24015492194255642137883793501068339,63077026380778647898390776755564084066218313923907010536086581,3109849250008075445639590812726,30505942512520507732433790361705527,5709682301696517112872505862614483629014391866,3525793483219752968948070620242,1709784646780773366659653855012436197448803,2416686261453242209030447602788,8564177685115730676440048972730814321442102377,85080896402660023916952910240332815466,664292329748109851069134687919590429301867,642511599809138600658772494793726065515628,3080108465919231488580385447021,411052931922660649335397486,170161711735163218524571506509409688687,20771693319791555742423152992590962,11419364609377968146825804879554119413826329715,2535607091896906265157354626164,1393966071762472661178631184192247465712757,302264220284781517737892982,22717170333582096497840501618285687,3070215825937757376390993779838,31879288760580645821572,309522350427382523064327305,2218658173474928583975114906765,93547390294867468201885062944094043680190615166094,37635321559668350360719,309522645611279106643565712,31436620943808122166418,28558900518838481963915570269691028,295009336552918512686439577,144901268014102835470890397018098179226,309522645341069722044570782,290176585582277488735952031,696973397598874853084086703286658026478754,29856974723800044570495393638948003,20203696656335253334610537183452327,374784271350003903954623656,579274657343784501690655370805927760746330578144090486994442525867,22716853391917377047885653850889388,22717170333583424789534391629159597,475120244689819433395428532,299841940201654579430202550,473913090099949039000689852,162183098000445252827989659291618385085,3525793483219698919139366247615,23041778062448813420871201564531904,2307781390870665064049204206787,30992789678531565876379096182627524,2535602259293131225980701777093,127614975214276902601035712001750801609,8564145012689565923378682229689880355033717962,2416716485041508486718146387147,25151356648452781277227803432656078,282921259560906670752144592,2535609512109836822241314643154,309522645521220304209157331,31436512846421143690452,93547390294846865167950396748064034670756269825238,93547390294870791271874525233776303197841316027607,93547390294862815903899815738538880355479633960152,93547390294866803587887170486157591776660474993881,305895277099960715561475291,301058541182195853454613724,305894244352561382028352733,93547390294855505149922998701237909416648092064990,309522350427358332196887775,295005647150034184015355104,295012731564508998083386593,272037974948632716422618338,308307963849053923833486563,308310325320560923475385572,305891440447448977056439525,20771653705709708188312414103543014,153551437575069246501985511,461828407164722774384024808,374784861591768865961188585,295004613916182279050861802,2416744296976890128236850355435,165508683444502859974632439992803138796,2931588309728621241824291495150,2535607094258377719380438392047,2387033736919700929538910526704,3070237586602492414321707228401,3525799527848742913905338260722,15416433952269241792575318232866035,10385792179652536075982462998846708,9817528122355640828064945041874166,1045399276914926429127296552780604568116471,34724099332255402363421858569460984,33507134947786305012361049418702073,8276074915343749669611879468178682,1045415228786829446086997191256831389113595,85080896313541645765621162123046722812,85080896392761338567880387636350819581,696978715322154376892464543856469834505470,124236203214690940100156617822187967494631274519807,18421373885451976025779508284618478049950407936,927948317252201991180957397785056097395277044061609217,927922373769325798920854030200395931908882486769425666,20203696709534335942368281015360773,51428221688646680533085964707167425763285436516838870438812935,4090226434055945436083524836617,10304583244158525925768669290601741,1045415228137653678605411398568069415869711,70157743640014903665579072933351521232617992297745,1393962083348219529123186785736290755157268,309522645611285702908026133,166173459780906357072363864557716839702,297428516934256595875503383,295005499630151183516179736,10127670449136593311019204895258464452118898576031705799961,309519988901836724865342747,927964761955897027615431705647059577983254320375209245,33507749008363507558419750500343070,155536227854777356755579282400940662049,298637885547795384210627876,93547211899800236261612730756377973401354978204965,28272963871258869768766672681047529529436486628227511132131588437003115819,309522645611318701143825709,2476177510334555939558418128174,29856974723800044444341829394275631,2060145019782139935793348877616,2535609513290770736327521246513,32321956572955123752246,232140618563709448882527544,11107099698849851438279556875300826427577113914,19797979183146072393871284064361788,11419364609377805867747980109444574352332823870,8564101457212512303560775245461622608483261759,29856974740725743986942751649832256,155536227854777360888154419647360277826,2535607095586705446473299795267,309522350427358332196887877,85080409535711157093089782210996247884,3109852884902137712962876284241,70709982156867038979312870918037096390240020573708151253245313,6866154746179223901575178622636254145697880696899511131524,6277859092851218323340051313500102785208278274854026649037,766340952447857191831806243606530517432834652385582553,165508683008698395317291650215380524507,1897367392932881491881692667666020116825981315285141574258726098328405102686019071]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 141221741644786645823795455089933696184812434823510424638463729247849198939018795797754765182882855314049833591565606025794481544243892190511508052555833843683566145191989463759152515746927811731013510294447339658715124450949048646528222699222639962624281506167194083106578790528805998751438486701688398174412624754419644117075860854859064652420473219870872052990019097782189180891297273530887671886100236277355621411776309060460070312923138539788926920759182213273093485914775078751762482537583031301294174670019349749712258565888783787005664806886703698515284856499371405157353078381085297053063145606216629108380356142186575369767473262708568366449373449766208258390194206203999491548901866092735597549397744017714299085398288356748312930799551284436162581121580119179217852793753335628646199482903566874672937772209477110679142897690116536564720362836338248722586572073499516318792242472185784231469214869669854624763979001723011803152827787179435012580385357893258918235574405879629969213816076918913609612735897532007686021957971680118545377970015422536355241267447717775311331684376447865909862410699208988139885614258447944789721702615673332010628908268362402617708343449003074722952337916466707395344780895033173722824968691960027862648947699951089357054556125908351013415330685737179228613981418045456205066630620065625533256121405275626708394436212820182158163382378022519275988234255381478195583466974422644104684702525067032450507113300434679909095333626028779410930949873606004042619042566552890819490402301281118437841134452764153469604391374366705053195848027319907903654370345228407355978501712587034170384842908370370990669440646496937784773047760146504239139534808212331204239245015556890367778545286452397810937088718573945131565195253208490931199379800420343863557396621007307209488812196086551022797816991827533402013040529891866706832575132846068022639171042574475258065171210523449937176505710638672167848187251351283159032595375177544525459989326934057007273227713737886756306193732071585389459477729157862756098180225858438311403270405095932200333306406809428014565106112268186745372597188408646699180164077458460777173616551973951628663267504965605029977092189503203590622086676794166547726542980273191893414055333547165232934481782890468069083552006931662912858525235285153368934800830364175638645381047201433741019575693702760736203374285066122536964584696563125517879737291444707629554543444492212274998674672621492016744385141181431316730042773005194897137896794927669952965079320225677235781501027247072236915843800036416425078359212175176782197507110996755812509019858021373021243076680841451935690096316932232052443631154371958180855989959893312723535358306587797255985754568407444057607314921423705114160090301119772092975240083923932070195053435611288213195827768906548988869399807386663493600900835866039125473060686673459383657426515182959234602802289635592913294170147714225990145855499986726412754412206556086972658403261833949744539454939812278637910695408987558801901837367591266858316855342594675629449453599836776048193782370736586505687815295553057910017063213957333356331328156616618236004543458211537750509551156483903361900247957599185597797231346018364710469219804097680654760655924122847089792582863585233173974868737420217116183741921370351006603381268424558860324479015677996312172611834763378564202048629809726901682143103551151133599634101088668449149423981772080604757143763241094034294700615475408344982539789121272028894511309807945689116645088039043440959972084060503911618855256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [249914985616125770868377612486201548333,170161711735163218229045252780795633198,307102579389785553017773621,305891440447455566609849916,10385851600766451952113692179734121,87700268425097217133810131649858765921130615447146,11330085396690102637437031897407176458206748268,93547390294838224374671497455036467671486335721108,3723878398533872721526152502934,2486078610583428340671041904279,286547594045691218167340696,147561995675193791893482961208871526043,4209126706414113260084251729565,2416735828444972180933292760734,2159197151871067814095174737576,336095397918854265183116970,295005056854223827994549932,2971186666981141018193452113581,24339961226686310358480019850043056,24339961226686310160317237393923761,70455412472758985807693058785398693554,309521760131525973862293172,1546370693509470987077466575958852003045046,232135009168202183385456311,33797804220431612354232,122303661740750168514241605513676725945,165508683008697186391436011189112413883,25477222188486942923629927127129789,1822459324789465032247671529156,24340010752750362258767647353642694,297428959656114364904742600,15416473547005324375427447540621002,3486291835015143846480331153099,8563976214690183759764965606263517004880289485,229723357652880235920858830,24340010752750362510993420037791440,290170532059437488628080337,2228543553112470649139099868883,3666868704901923072204529734044151641042544093143043214626471914184408,305894243776030252389768922,168167139000267018580145671045872885467,73923858245385385619517095773011655944573661146160788500848352,3783299521305122776650426032013,24339961177118580614634365438304142,5442013464301227563433993512403014267075600340,5709682303027043301730011855023843929941483480,691528875995730761406557707333535626338270,23041778061239888141703923252994019,290175256731939309749280740,3109852876342722333381017640934,664272391165903886100738620193052010520553,302266581756288502347177962,166172810664551530611238906168535425003,2387028896198043255503705382893,20771604184475455581202718899085297,93547390294838224374671480529630613868852825464818,28041933645486076698612,309522645377118313494061046,37783526007417282207736,85080409535713575534448358878604599290,19554233678300153738670968645361659,180782877922809766273437100696511193084,27451890065298370502653,2535607095586705494856106385406,748375808098806508143829180769042648629685123922534399]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 68447521327574140071045610201340684579963797082078916460176349415848037206470477358228870907452684799968965571029660094378167033119995059781499919892191031674254411623977263153367707172796218137417246830577436273161165442222385226294881693325265404019470764382191898096773716938365923984069910650346758500389362622224226355995323862839274811424916696638465691018182124972072430473337835581672253200891781728713222408608301939457601397290549876523383440707329579760128052429468694354229602110124869785978800379849579530726152581111109362475107189466609807525595635185417881325467676575294102304469215881590094101185531469171862329412268169551326395334221404567970920523178563927189144604779860971353179052802259131435533911784842123881397633578322299544517561300022781616343587932404089661658199114657863631832028872193015145919161730461739858105858738562813587298141283144267572803408605603440710681632457443085281252834548954090775853373414180026494049162683071572471809664353950856227795467811453823047454028888157177957464335815698940146765149016827477659642224300593900649579627801345640044600170892791595107938031339231481447078965876296114886190177135439815478049077023167502116176388202199689023837692426194153637849742476755602271711613249716164481684228681511671541121774718211645337079274084481248297811603804803522871065240886193769623795766957384340860657932393332673863990242515981493845457754187308955650792102440984534334839799522902155726733733266120573540129262836577989530290644215231610806603423154445218350284409111041525497437091437226571100512959508955286076746751672179822712202909566128578725643254726374745515740124879298100785856890588307783316826303461465318043257808244778656944728554676965425345553000909252952527032835444849424049321801786148991786618937308183865789397662026709921894682110850828358328658494939975572250225233543785148578747417243836020213300111948442511459255994802652287897517208018067770599266339664860239788905791436129815258245738667095309502124506350827453632573879322211416998452576266273626005531097868209841312392308594341278214080419201594819149597176812243506050705287020882220998648840989446628893615408374564806492547606266643377862472043128874129959472653140927787836305055312384733607436340002784388746330135024998256052156851823163243560226005147625712629743943824350351842002521367736938354760572538783529137917810019488075496227098513577030540745842730511168190754750413789205057936846517307548223641995003556084288442708732012385170975415957432705168845391696176444160506210802480147166411431032216685417770964526828785959588083133309661111950522944551643279255966569197084339547327157790705361544675209956290290611583147196699086568861561984043202565444084596678122887826623757311404662196626800554162182707661061641769350130818738595119835758377933437270626125523150017596757139978906244616818068691320454377646220761054130645739891723071031560152920718699560356637071049710473303398056727440377969571867115532575714225949544058655228285300299112937940786786062999214894369769249047912)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [302263925118853128750178335,51428270755451888366950089835903766760671970417497200353255456,307100218206544118195167266,170161711675732421837358766970957013029,11419370061870314014533149122806187273616367667,85080409535702692103018822832827572278,25475964284228668315058909844971575,305894243776030252389244984,76738991254134389039796247067680256345210323833075318873890888,2386991415808124235677608484938,2505885652983044014321581727819,2535592586410618588272556220492,14006555826428095419675884380261923514299490381,1638841090027471652714579095282313921339473,10127113704334950619196780080748165732237146098005663555668,25074467756775628399425186136653860356989136722416110169417170540745048763181820551256,305893801954967178574831706,3723878398533872699523302989915,3486185447329408450459689590876,10385851610442729025953329240055906,3723877189607710771740029984867,302259497341767516307955812,85080896392761338567880387637424726117,588075060921531483399199931770689956388968,7699832329545455500675385763673504009347192718197770035308,30586903716127367748288533996118125,80427868042647220530197195795442475119,14929646208587667054961133485564016,93547211888908541090565722284050167391397108260979,24339961226686310160317237124538484,51428221688649238160918622690499655355122489183551096999125110,1393966072005841773008600140051299075891322,6277859092852690205193584710235865501901458945594929094817,20771693319785061731812100383187109,24340010744287881575528233358893223,1350402616338358482909352967107745107058856,232139436386788674066751663,421299992073411565859115116302521624742859346834231548570367861010,168167626293139806569069137491748036884,29856974723799011120373950611497237,1328619227943643260343851763732818035745047,170160981320802880477821166983538057500,2416735833905857015479290962205,3723878398533656513543022616862,3723878398533818643129607954719,19797890041790804109776743609540896,379619974628471217819820321,2047347418577496177410013833326671870894371,2476164204180808097878546817316,19797969280834093634738913020616997,175075022477889252636938457229982024753748142179850619021867158705099758044859742712275241,7356864657108652269365480748969000631875487073963955331372,168167626293144642125332160143993217325,3525789855851890149130914537775,29856974723799454148540266781778225,20284846164661863190820626042626356,20284846164661863190820631143326005,85080896313541645766305691673683796279,22717170333585490824870647099400505,2971186667128732985183248458043,2416686261453242204630790316348,3723878399419406447471489753405,309522645665370679878852926,85080896402675740247755807804422824256,4103816290599479792122311665905450514641461572,9817617254039059761327089031881032,309518217960358054099689802,2416730997464582686622205387083,455780973855314448506560844,170161874024150602186683363631688589645,2416716484598732565962380058963,27585225986601521151314490605478228,91354959432880282401487286807477794930690871009621,249904681042742823795219638687345451362,22717259503954093588206726867984739,3070159005391055660314035691876,3723869934872201469844639752549,22798022677058223028516900739686758,379621450331966111025308010,23204007592448571530990749651607915,64472426158248702742460201314458149238,528174730681709599561269216942865997504892,85080409565408413800796561580231369087,281709381649680333206659456,2505877188731221047669367513474,256944621485902977046376158550237137628878234217002234190974334399264217145739,93547390294862815903899815736028465792811797488013,3080120554292146064316506055054,3109858921119466405711731138959,93547390294838224374671480529630613840265523143056,2525629821499131894841713500561,93547390294867468201885062941583629117522778694034,766340221295314734077308738736195877341637344662299028,80808812949,2941491830782053207821417980310,23204334450932379989894637319299479,309522350427382513131168152,290177175950145438522712473,232141652212138812049334682,232140471224095774313161115,275659882268902548737270172,34535439787401395216797,27451890063096927396254,34535655960183509000607,290170534095326230542197152,232139881090491989481660833,30107896891158667108770,232139881000369397924503971,232140471224161745010827684,305886569966517757754614181,93547390294846865167950396745553620108088433353126,305886569966530951894147495,232141356848038860350169512,232141356775963674126197161,93547390294870791271874525231265888635173479555498,93547390294866803587887170483647177213992638521771,19797890003100454867122787192316334,475136182460442759760322995,470300479181984243061498292,484807589017359793157972405,494478995574276826555621814,479971885738901276459147703,11330139817942382129306217776968309190312731065,20771693319789193838515575957365179,35422018535405177446845,124236203290917514171772300201095304208462119575998,162184396074659886977672723640276623807,51428221688646680533085964707167425763282926102276202602340800,4050771934844069234673156006338,19797533475160657814053705651462595,34978161645170424455620,34977837320018503049669,1045421876955326675546151443827780260143558,1045417886593645253273450780459862547931591,1045407252769797822236934278108339478077896,1045422541163636755805758696955764478583241,516727000111338684679743471179758165303415802057177007663652512202,232135009168210983774364107,4708209469640469085266931007225687776700137375014270771660,20284727257128865654763457466507725,27451890063097732702670,249915471938308488546863392942776951248,24339485793635942417332294083846610,305893801918962566251749844,3109777922941762106782305296853,20528215254728510756178784722493913,15577900838654786720336648629002714,127614163531601055678312773031934697947,1128489725652601117975966919561497952188908812475802076,78749331356168531757976362789367306644232592333021605524120029,493270070439323704448000478,473927257325489637652701663,479971886423562783526232544,470300479866645750128583137,484807589702021300225057251,493270070511390095652692452,478762960676014545556218341,484807589774087691429749222,470300479938712141333275111,475136183217170658032099816,3922026174300831204135430169065,15577940457572337426774320805454314,127612865457386421971531758788262633963,127614488228418078286394785477276639724,15700770051611886245980391699095934060528148974,15577940472081513693895267054526959,478762960982228530670445040,124236203236469011258548389870538270104617715114482,15577900837447484358381668963328500,127611729563209572565275752648602165749,10323464692219389262976994750356630288521371132657310147062,1045431846976502294323450535199001362866680,127614488228443470303939665923268059641,927948316984484142487923974244517607774122955999093243,1851263690213724078240344193877598519566845,127614163670260012812925781173921718782,127614163670250338012240014369685283327]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 526184920037467826094125770363683141820757415589097947550399608368624807233366702606775147737927201270310664623766751998073161323651356286040334115033043602280768504495595087973878495554654715000162624760431016894278640033426904096352796066700240162208217794933181645893929762426700875314930385719116388368041233193016151585058284577781443844600289634170148466882262822426791631666850689634916690364190131917387665523113514277965535766081062742704626584715983470029763890773996691767428748373220072816210386391316194453625340122879739315151643038264480206914718942894179806123592218058830063888313144964165484788599458251165098953927562094486230914163997827471796215853415930955843256973443855261452795349127735737244061344757173550065488473265304395647422210412879022954976935221241088329745481825988296285133528618122480741988404403325453550437932823257434141903927775276927910876847320240508354513558417418756574190757725055557435391425400673723394363627346093158436703947433559962182258819117893068195336551565875244633288972507315271181454740526429023790867277516872065100150451119293123558763071318506953002544272986725179617094188128695929362859640747549338523219331287677296695215023924072192570766062406476427837145637171495740337784601917106266456770053869450939191240217732119748634396605454644778161943386178626900682172441179103365792055035180307815749548977596663431374592495191709665410298020945919746081348432544314439400870913413046877557626329639347407287673736449096805051442749022620564218067518983626848987553368779843954754760693005669211381699573554802239514702449744876841590466785796707428246688968299954961165311350625781854605877357374683666288477119917684535654525260779347945071451822931690379050653184272982767127382085388131217864881121789632153539145656681093514137199245158116757835050541894282153509991716010436313845383018574743598830113514389721422491046441462530184597231843196705522873363662857354246570964898557696897799921494286143861022944027612436777572263146835940318570931966094450045151994308946617536814085838582973970531496117681349014703305735750886127452685907729255014603497124590730794924775591931223162903746233031156561827617533569116239617376444652457945011222476756747272880287412580505313283527812362046576265969491710690706917480272479145058042528533408178797685117663618178527916511436595087426884025442967362339354433846376241655866384784911614288847998504302511013169167661903511278500048487420312971290372999759094248029974006667445144191883394059731441297614532106743537459951595975843196286241904510980900243014068347682962012650643761599108817293441862285934044375922810460786745828702814750713794851957041727036156512805895316520355408574004404241140735662157520939759169425372545586324763906391087039436891615582853994171282957764716931131414950365926326558757774827374586872878229003015747937637038442354515410267109492414969723627058021710422297253098880816516526685662023914093328622240259767410762200890970729841631181504354240152725513164531375625280971265688105219695542596504009123953524514931144466261672545339142960953933858830955343258726784683430666211356680368856517030337084570236634444690389730921751761669282448204293975896983504218028897808564226946129915403834748286820931965076847560704181654143015321525243667217849800529378437307137724274781228381964497546580401726635126248574631628344006972998813350615767160701839377853021466840734808469211324769255646476108714560757155645036840101063691193145992689708787778442728765118049028142206019638105829019092)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [127614163452362010765636554326209241600,127616192158830149749253019072460202498,127615705321573701272928588130626445828,127614975214273275823504801724095734277,127614487970920505485937615154801189382,54640601648418949130244996160439837211490524382917401892135434,127613190015554162245758587489891787275,127615056294389252417695153436982518284,56247539737580385584830943202789966826385478898586473663701521,114736442708156339671885584737364972617303595295251,127612865378147377058819493693332169238,487120777188765625658197268316606938983642980003566827828178493978,2080011867345974132076659447647800379875868,24015492190628864552934718363148829,696982702843813119293798148591810379391521,85080896363045947382709650666074055204,2535607094258431808755455009319,127614163769315770942289491918337090088,166170051821054269872063601293450551852,2535607095586705468466754134574,127614163769323025087539018849110139440,3922026174891271129682211676724,392929226726647975880303157,34805288373654612761776108930769462,3109834742898240070094595465784,208713946110515726623235480170980614713,766340221295488978588484958836159526374489356179513918,10385851581423638838244436716855875,245252951073917751644234977377365828171,70157743640025538462962357906585871405426489991778,9817805476541227246130353054196325,10304583307029900516083011270189671,9024429349095976924925443957699133846283950257258510033514,421300394028676836376553340483909029916797841621863246600122311285,2466271563903627561574280602230,127612703237733347488307109466493559415,3451289535064602879867200886691452943194444367400703047773876249993852,37783526058001260552830,3451289535064602879867200886691472219272171609629685987936154292232837,2535607094701207709722965877383,85080409535697853300669314743524958856,295012731564574978445976202,75110144357079076757814538012160074380,24339961233939865276169993921372813,305894244640820340917936782,4090256657201417730233872261775,20771693319791555688360159812395664,81087938364829725631864089626882384529,309522350427393520863945362,424361298036628334422663827,77103905656923706592079835640368341654,127615948720404558945980304582896525976,40639208133845812092179427842514153217196564420209469242765369989457781406,5040556491922684325423984145753546039837106848,20771653705711035759335793118683809,170161387157165462127364983178034946722,2535592586705766480248910160547,232140616978440181561402020,2535609513438290645730796741285,2535602258554919147658795328167,1393962083591657961968578336108847453708970,309522645665364093011075755,2535609513290716693142194070189,20203696696234380372546760627724974,443704111907190299489739439,270827720638989863851303601,30992789678531565426005931521188531,270826244899602522196091572,291380788044465580995551925,3060848114840774951101707292072004438109025478810560323415181950702473492973757110,8564096016018035967600820571492275281600946871,309522350427382512862536376,309522645521207120807568057,3783299521305050683868794790586,24339891873029890508270741239014076,297431321127621364546642622,2436561008569273250905637692096,10616428886552806591494512167110823611964236482,3070215825937757376390993584836,24339961177118580614623372737946309,85080896155029703065822422508480438984,766340952447857193161358797574906832757571239037379275,2149287585451821041273694200525,28272963871249226791872109663776447828910735107213729790171380461058564816,128620708262804572127071368798993837780650192315100,278084522940520854758367965,33945864616762796942048,6277859092852377994760805281511906971434611221040355779297,270827720116697672877875938,309522350427345136446743267,309522645737434879845343972,379611415068972046080713445,461828406966557793710744294,2416734624242041517306731406055,1198439605763145944131210879720,20528274693986792794075822447239913,9817854985674709519345596144853739,20528215268028023045654385540899565,30505942491965964551548546917376750,30507259758094297359845538634441455,33507134947786305012396238086382320,3451291182378387842306182971349349716900813736515639502695720752685809,200053681728310121778990834621716144882,64474454428919628852693996208845955827,3060848114840774951101707292122895022674537463126769366211961629129566286701830900,134466714812128183962165196836142137677095854678773,84415145965857205031598166843845419766,70157788241512612778945712318881369633724371542775,7699832321872393558616254425280918529021536070565081359096,21371462704820465409782526517331790131072771262188796267317768396618622808209612382969,766340221295314734077308738736195877341637344662299387,301056917940763960295826173,93181881081058901749394123875707219653811752674051,291380788206617160766235396,2535609513881102610678624527110,605584246746197078994593355944921733836165854824985728014264443660,1198448068243883281724101403405,187015879479706860647317169996034819164666035684304270849281102110890786353118023873635091,127614163670260012812925787771260085012,11285505689684439022227451072618182808000537366,11419359170842272489374579214503609229007823641,5174360963117194438887455758878790776087782173,11151728446396518847837803565365941759165604638,2941476106185883858585937912607,2080014540567569833150925644613477519565608,89161814843648758313173840541033707847803258151723,3070159005391055660314035790636,14929656102436279525083733486215983,3644782009966909996848056378160,20528284597506073771256902223307569,168167139366743213669606384996032979765,2505885651211868306681233515319,327647232467458000446169912,127614163670274521694351237299176612666,360276275998833228307833659,3783299521305122719464814519101,31731660751601301824320,4103816290599479792122311665905450514641625921,455773741704693684087202626,16771870052986848982499217930693102550410666819,309522645683327904588473156,23204007592448571512971953095615301,85080896194686101006411829217623581512,3451289535064602879867200752729104691951578523609930971023213295739727,3053437421129586714594598749031448410802012591633387199899178740328024448269067100,64474454428924465145944010310200107870,1045415228786770024967177528339893042946911,30505942512520507678364206554194785,8337613895966822371846234241657208930435268753062252553061,44215688136759866504015519852659247856565772493673,170161792696418813032023745024382477162,85080896402656397139494066352808698732,1361292982525135331724626327328187385652078,18499657307960841639601579058701168,886044140477804101552292923017473911994033992682840945,1328619227943672996296959893883611592532853,33945864616762796942200,249914985616125778837641376060657116025,2446464529326170044689982727037,1045415227650875848116738128591221675926398,93547390311206340348725438267994816605039126553475,28272963871249226791872109663776573085391012212790945344948479819519009668,11330085396690103172306927418455754995567731592,85080896313541645322899304354017485705,309520579377813059704038283,309520579377813059704202125,1393956766192847482679684316559761602945936,2535573241236033231804097733522,7356553321449363684415541616944503482122546263335631397780,850126277130914881896612023194734628237969880559199127,430394269459054414750065560,276872350151616307126084506,20771693323419513666771573321016221,20771633898668046550527693212132255,36750364191117461693346,1143455502731183454441371067261949032744701708780643236,29856974723800044570508589658252197,232140471296223759107629990,6277859092851218328784569184096465289000543425452135326631,1350402616257228844494746285356974880498603,20771693319791408114416370523710380,93547479546854244048882844978478676731348309124016,305893801954967178574832565,2931576218994883743416842462135,162183098000440417124458994789687239608,2416750342048872217334233080762,2535602258997929242413932225467,23041778044314926414897535674622908,2466271569954862256273999831997,160191284624064434127591094443447985089,165508683375174590849780539293373047750,34536232493511633544135,2476164203885642158507863909320,2466254643222392087803586421705,2416730997464690779610332046282,232140471224124361615483852,20771693319792293486003939354616784,19797533476369140695613616439698388,127614488258160077204052438973808288725,766340221563206829940380081576651560845925394345796568,93547479546857567362162142572236064218048825304036,93547390327539891932649910068402774897811853583336,20771693319792145966167121294959593,1393964742047649517293214434507588628390891,170161711675738466466456837949214434284,1045415228786770024964078385263516754453485,170161711675679225264174769010278147054,1377625205692152407066635480388357027013622,421299992220597006201406630215053310787706081967306351474981643263]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 482418704289613702526184893725488319614107662337995372711956714926051505881154865132850932879712469333075097229922312281492988576320626190161364542363427469727373850396746630925505468136363703718621992082132235633709199629265707255389494870004181538011670563061138336560198657611754216471580533135548852451838755982529773348976303153405223205737574412922188173183442227966179862183356760560819445960809818901035173009633954806530844430411179219340882858312732741043803924514005791013126742096650127666050706100404973875396360745043728423337317245750916717698221713607666618124759547506236176352402682182345398791434525380405487452466057599494666681831048390641898020049158367301542587715410011238886162702898616753043415502176124140675389307702236964759798906190862741803845820203754575677063639263222360046913740469569818150689778235073801770472841831245493123970923256879190214674344197325351646507596360707593703751407137246801810840859345523218810051246502695917418980269092593644430919982609915206112899039801406559106619187043271822350866874752280907124164039322419225751429713649482910496906004499485922381947346248029405487340158314650390390596924638882130349285797680382542355403774524301781573243655621772429161403407856912562245189460423505803557725451687945987135230813830814761569082407411863286628692687302406982591598117847980990164815138542720607617529923779285962081250395714419614122225374973923943059813683700290857652808988386102992201867431028251159978276076499558713623151255826873963829316943646765513659658540014873620040018429349385101930534920032393539029618106571103989067095572912599798585563940942512143738516151391679514709573394205800812350509600582752458043605791814700389322573812355716271587760517450698990606371452355528292323906628324680751629999762005299680546351150798531410617510385548521052753039712341820178577105302432276757474678144154626486220298624397940730160818791800201103103351124407912649878984075634023593669780064910168438841392496857906813341786838678552017255169322531471670603424244010463668257610173713725125484870044878116453324741066755295206199286789367896471899866666603676708415692030237086094366351134515227604504307924913657695831938132232651786835049043312810456092843320046795559449722229750828405927163904334131006644761002458618373683966844394222114358634426969880926294681913609370537356882079408955575743243854669459018600035225214601280200171763446591493705859897373299523545364557513970495367688254703780011052344887830142743799388823795018730884934453990974945364031499675962842373132808630952252122944330991337103832956869264884191908640844320024789118084785399056264653593021203310965996774837698420146958654330092760288132712456334262039505836629262447521459320354355971170864002033062367896546986117200053139737480811711942188176856528961997465353592025518670864274498369262223485595556629522223513641907217611005580692809118865795562838110498943225044673749823154058539639103591861266266434874592165104578939574976510561887051145935811937078011173026527728911691981998754641570382111688356835537588452965668518618808132217281628777688658628355603777547457924813234146730499586920922874138219581855368559447406470084686942421706716024815470906645996312728057494454171049983598964674875473176768891593362110110247376300361572715700527049122479506430098850789786287004351454537135413316755976513127258183723741543617497673566341080892434914857167840497168847711161800637643099819190374232094123714903469412125117675682319313889487103789140418610143383039643992722761646606557733360343726635037327688620849001316896566830657782942093638552842902320360621054528221116485486499762894115216802547921982)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6277859093584288653627065025860241127926096443213370795009,24339693802621833905945888663970837,51428221688637180549403190755874567466091319060943444579886232,2535607094701117602550878446745,1393956765138023519500501265801823294071964,2387026481888719408321318102173,308310325320560923471226014,305895277352188717333226657,29856974723799011426673701659518114,1143455502731183454441776784789545631528675838464566435,301058098604442271745057957,305893211515041631793325222,309522645683363088961086631,170161387157184810844229640143780193449,309522645683385090199987371,1344958098549119567596820428321615412995244,1355847134777426868172242540457853871727795,93547390322095377144920389824554499425608085710018,3451284599556591455653251348267760972199495443020955822924337648116937,2505873561363520493809108526282,2971186667128732985179490133196,1065633463234273643274803904032114844185176068890109134,93547390294855505149922998698727494853980255593682,3109815400085126236027799708885,93547390294860157447908245904282658178691236799703,170161711725259696586596637274514924768,127613189946229520045777292095541126370,3644650234838872595242509935844,3644650234838872560057064105190,1328614574347375814909092237896666904012008,34805427035030336991898036299474153,301056475002731210129548523,15577940461200443051191518370637036,1393966072005861599396469128630448390350062,757357466723288432704361612388298419955315153907492094,1272149491666300455630629935343632341795548090330326276,272037975092747905303880967,109983440222614745822390717655264874065014175999243,5621464840279164165142276599193204191254714437408076046341859241960731,308312538623541226846037276,170161873994443674810379488980409263389,2535609513881012503499825980702,232140618005263095088588063,1938474340558784110688535874320283033806114,232140618005263095088588067,162184396074655050831618298210334811428,2466258271770936576136882169125,37635807906655520171302,1328614574915491267409345690714395243455785,2268154010839365443557045314858,89162350121431196292600107611692528535012961690929,162185370066125327062785836501350491445,28337477783860356850998,11151728446399520941594979980969392207455855934,93547390322095378362132392525835404840210586314051,21203890422930093482949691335114156016521585433644731419516522526130382167,500954137036069310561805299013702625371481,4209129131350365186308995196251,3070233958939589835101693486429,898016762872149656291255209103028696552810689633330526,85080896402675740247773828800002205025,1361294976367129029654307263721905242252643,301056917940763960295826789,267797479325164958576133437914493939502587311560049375098006334948676679411051,20528155833606477321852210735228268,4817527259872215459177427962882503084426274161,301056475002685020172199286,127616111029211080317120609160298702199,93181836479575151071495873584170143083759627412861,3783299521304600310704133350782,2535607094258197599580034999679,11419370059213562260360335786233821295642944898,170161387176995478250344712992152626563,28272963881132700679921476531924467809723006765714290749003201416231036294,170161711675738466171308932769861608841,170161387176995479578258060530851784075,1393965406418169383378602482667492711867788,24502240263407307255064125641106829,19797533475160657814014123232863630,270832296386564773354939797,1393966072005841756083638665446489824699807,307103760846235939496797600,307103760558005563345085857,149556162207236700313818019885481993634,170161711675738468237722624173541434789,3367343201196612523255367607720,2416691098189592370070018860457,291385511113582564570310058,307100070975003648596125099,291386101679666081696851373,1393956766030548583309242237247358872069554,169496124023136533399024183695038752183,127614488327484718076012353224356013496,8337350470526535882882504191662732401878291071898101097913,170161387176995479283056063775311406523,170161387186898998563943117877562844604,170161387176995477807316537878547277246,500954137036049498683407419134532070319557,301056475146855194298426822,93547211888908541496273369333615166344952295728587,170161873994417072833943271585253172685,170161305839356538904511919130093037006,162184964378319172772461361541666579920,278086146560290307428066769,15416493386689754228425211498800594,2367227903445868810942252328403,30505942512520507390133830403007957,1393966071681343026392572956842415966135767,2416735833167861145144272922072,168167707422769757367352431100207048156,2525699947609285673060258096605,10385851581424229206165167360878046,1393964742453327447737945446085342686881251,11419359166853939355964118993242548166002222566,1377625205692310888781762750324126901085674,2416734624242041517315589776875,71786506460147886157128891323620042220,6277865082452846115486157072232422030119096391475690218993,20203696656335105760633734359819762,89162127075854955223110438468513711167776640640504,1383056428280954676523677755275740563908094,11419337388782456445625109161842596695012025855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 559795219718773984384165841990986963763849542320803866887260727692350430223593504963019622412577209445640048586548584945225726169305550901611152705857884748702150455845225793196070723106535325913176692955208237302631625547805573862708487117634645347347057278367057506057572094939252011057230891952622788012058818116499650654750483494398225050034072301057158212475342014354247163279139581556966506155329964352621382597509437397169375530215812516295228690213023637878415310400207532789915979965663156154027547503346439212188339106220896688454979023687119903470362753042483987064810468656768256539952508679988290730895468806627281791622525237134667034661278334404502112042917728314101952478351595304638771605330383158297458825996665577674017921618587436094740239620843902384991556145965295129406088942532969857438716615066958930695703176645204983127591116502125104524203661720690006881298715483419855875163560511240119448731925140024938335925259110010371021188310838228607410148962772337628492700121560047902149586168438148295192400626374863343685129356995128603569837948319160394594692123428274009466137064847315625582826550294018661570829734449143321814411729402242059149712782948436126833227122769615453548840462180605962076973914505468528736923620253051510481858688925557811359721070449021605222615966875362458619923086244036318104736088903836195104578328786446195337028933018305909392566256792673477783130940005788194206827552155033954360581671574081152801880754883823015387418477554044120080250004630162474656549503415712675576222244461672408410837289274065564955678317947976697657857492333131934457467064729123379166502228959317701817741957480820330449247996931531522980833283603564171773283567641226452927210122237250752284443822782843548630349650808411436451920115318482726373015592257809979337782433223389494352845506778421365263058642380322207091407118640032418502249662867310854061676426442821808452282682175207344039981714838281800026449528943407866617477202196764418660411334300193117434147796376570398646267599287458472399836095395072142358723902063444351018828589457370332723060099456941769068947698561268953906256269537259750293711599925723684960488338310970567883180593857677335412492729259428310404036770504500672409106772232275618061401793256965504493906689782664378776379296915887004713611400590938039722941600231465602673463189782157507809513055225055604616279189427358033157566956720561485391969435708316577753675043664751205787208845623972836639955100037185978349569030622851539881960339487900185491081577536078676810048844978723586654364505767280901770073918497349381236329800032733808960622567867241237670940662241536989311175710373305499646623785315005636697580769609130048200766734320284472353818653390074195233321234262691621476279093913931677423858688005849712484182916686613625932253074426232522220371702230572789413495446499821910457882960658530389802001808681323974358895672218298473644497620760120284548512376534127916566742785151709115682377105356812318147536016301190732778125134751427757739789233587037704766644329226146066253492907255096878014531286828836259841391725395187337271230931128310958401676312621417259008891166636410113983849127684591504296427418691361868467195192141859087704131710346656084054213185439701282155276913164328225265980291283263029625283680315918171259684)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1393962083591608452834948687149979853137408,421299992073315781233789170738705672848609011217373850010622273030,162184477570773288781391506868415768072,89162127092199144363103207160990610260553107514893,276877515438073544204887566,127614163670260012812997849763612894739,20771653705703804437438931713140245,4708173544468231188947268996230387821516756484157807928865,10385792183277394244725372342642210,19797899911457505734579183186617893,165508683375175800808833994832396428838,19797899945311118176718737043891753,30993423575167157947656521119704619,11419370059877770491264421707034487379055355439,25475914766627096899858909533480505,2535592585820304750312342201914,170161711576683920953522681025149281906,1045471064151890058146764542398777581676149,1393966072005891309957411977757045969331868,305892768721132865795925661,11419359166854344964544528916396064747726841520,11330003724934358199344708042848387406950835986,766340221518605340207689127308573354456734144096282557,165508683335552044010389732630706431935,1393956766030548583308651545085048317290435,11151712112845665367448994356736367393067902919,1045431845759537900183388970776558070540232,42187652779279722356860137031787287913926141520042285142401819402342016975,658863766021016652439493640068185622980561,145067240591666200990370797884399528555105535698901,170161711675738466466456837949214435286,170161711675738466466456840116830545880,256944620407258254342192065620479709308863135085209582902617898995761222854620,309522645737428285728434141,20771693319792293269831157240834017,170161387157184808482830267710433142755,15577900838656557824017485021882340,37340732067866298296293,277152800152191964793673475789429549030,7699832329544117379730918815495839624162635224933969569767,1393962083835076601077429068948825547220970,2416744297419774144188091246571,257529537037775644066326508,1328619228187190657304275178594025630345200,7870416796778450672546703618123763,170161711735163219262189078873775286260,139581970548240167778537205173176538089241284913143,11329998260475308545347343552521322569711527928,3070196483124643542324197959673,9991888214350968814119713547621922381224421372,10883809126617787026114881788315621924576176127]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 155327148981969593262078530504692308963883354004798483233600962541743056248792596012398777753636202340184583392277550163485792465766867253333159880196247439958937031024051877900984609327517181163524493769783400382742420181614935715271811581453194255245933047298317365941269430133252549199671367404958487436142500656059785934979466371212798231111122728454536541875153997207246867465863650990700776185458862822052521581898528807746141405887703426406756047049005012300391521681907252220560553145610086355280118904825130152066664498988890476420903295936935960842936158127394924573477216275202717976520581863744526241382286538507582587535303577444335163874870696651198985256184184246115270514142967207395714611390238355728586491859784294309085069625474998776978089971502953767072107464051090684011037508789033165810431362527284611933297876319971810053300527117875000824003954666915656229246559968000205551692216037807561011849362463303653720699219808500920682450269469902686537536117259662820694674827548387299057517488808892406350278590360862535033422249475139731235023071188693925089044781058217980562874484447774027149550263615013882524235148962775170550645562767405434772467237332393992919913023073037459973086611889766188232096572814437246871726628685747035569626464725198284927053381204172872184236800438978418489201834810428912527938568320189005146737584589544672670160305526075475334392985012255604364739190940557782210552673930855856853574668539257221556684759692992752312183484878663608409318813091160112120621337795974946134926431255586787758545156499852704487817818580099045692099768130465470436001834637796228645188513111437513145359428436670454841010297735206463877539124844584829039415405155717007508145353860400426263905849459442937450630031735667325953022244548252300562758339874920712319229890542545462461401644675341459242579865063495614886203592002271262484731602071154148819173035890695288096962186698427533229237553952020886455791915757298660098039523173625949372440427117645647199326243904455720147726334426202660079023288878947791893282356742854993517589702648031251424961581112502294473699049298159507120285953421062095508271549033044394929066206383428381246526089584311493345747692016174988875628832478949930894305243970839327674365564060881242090513645105678526057299048631208225230775362510162116267603999545489471670615102789928144493794529398281654872871145220047021753208020568889570174925192971461940157511633491416072840353153116505664157885016739578367647330818908814619585775485821928066245837390394013328595826592082117680437065434507425994479579308657838118330268879025262454854007451182056980476043932201353236337314903062138429043608958415740387245240236061764938621493672243918632882747911879762243020269710786291107565885821945834907888611196263481303613632849174258978927147376570200062638210015738975370035670069510258737580503953915830069995546501486503862890096532197603857416590058261361868632763843632544439348698131601458738877012568381850254241949608808416303962366616661423124)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1219699624023916409071173391831347541878787,487120777188765625658197268316606938864766886309221111818554746896,33102794085684130552885765512669201,127614488287876683514085640418722818067,162184964348589266507362880291885557782,9367540694089609620109316555130644575476742916717775988759,1901694739825431200318865025048,8564036103721579939568338683324339871193114649,236630168525242201011784164345737685018,272039156062756743654942747,252695752418821783437715484,286549955661304589926705181,170161874024150607647514108777168119838,2070082396070606803121763002399,299847992139132936864180256,36602538098514862843937,2515783127044248857767552493602,2367224277700905151633784055843,281713662087026933195384868,232139880982352813545138213,20771544752475598870049586455521318,19311191453972050033440985976940583,20771544757314843923370255388256296,20771544757311302148508103154346025,20771544757314844211635815912056874,301056917940715560309368875,308311357635548745169905708,308311358410205264472975405,305893211623070826770737198,308311358338147670435047471,281713809678976314161244208,93547390294838224374671476896359901082432236857393,305893211082638871486277682,305893211514984435713845299,288967363930093960963303476,232139881108508578425088053,301056917436312402043873334,281713514026667976542922807,252695162123011424732063800,272039155990699149617014841,766340221518605329571187783925148591938831727251597370,272039155828466208938666043,288968249680091657078319164,232139881108455801866954813,232139881000369410810062910,20690395310649797412246706624407615,170161873845864266939069920896295643200,20284766925617835291709929013913665,93547211899800236180522674986824556808531634825282,19960248367123705286459460201490499,168167139396458612234195316387071666244,11419277493768641779502618823756221705795676229,20690504260255063308296817848395846,170159439827960020023282948350639351879,20771713111114525105770312188831816,307100218206544116047685706,34979134528229899413579,170161711586566885986520914227554691148,275663423106890615898810445,156867971265543508688106223113831721038,20203696699860567391509100359100495,299848877636891670451103824,162184964348604984314067455312108988497,170161387176995477807370581054748371026,170161387176995477806938217898334758995,20771713100229321996097088110209108,232130434375680703805565013,51428270755451886181422614536094513579860275809799635330836566,305893211316826052109543511,170161711735163217490797178647220332632,170161874024156646815565215604320249945,20771713103856099454940975634327642,16308959019703579126715502542465115,20528215253519584936564141585770588,20528126123041697027492330713655389,20771713096605939044442722176870494,170160494651914738939493887918433380447,170161711675723956257478372810704300128,20771713132870319341900042313148513,20771693319791407447804433989118050,170161387157136447907748275269612349539,20771713129249887653122488771029092,16308959008821770812499559601678437,10616407081232149698219530197858530357537679462,170161711675704613444364538743909001319,305893211316826052109543528,162184639830051325887412729750126340201,168167139366744422595588153395411691626,20771515041914656020911993760262251,6277865082452623075359752651700109625896469896566115674220,170161711616302834371581934843662968941,11419277493768641551707140648055624127095416942,11330020038548739052325535355869743740246861935,20771693319790375024679627055868016,307103759981406268281596017,170161711675719123653685288430693525618,766340221563206821964687578399094002797180536627832947,93547211888901895193955931296943085123304700258420,170161874024127635990401654025718081653,757357466366253280307081752089332051116337114344597622,28272963881132700508216125805619661793194488102594910305353398193086179447,93547390322095376658350539308143811403615170898040,170161711675702195592725309485559588985,2367224278143627009402813294714,164844069446611613178221938290722383995,6277865082452846115484827032900631629529970635055411767420,1393953442635971234255861840186426110519421,162184964348595311136460916043357890686,89162127092199144768979192290510652785574014888063,286549217611371267902941312,301056917670499582667139201,281711300255198967276513410,170161711487544981027399942411187660931,169495556076045085348041157577925470340,11419370059877040304705600118988374290326366341,170160007824566649727988502188437547142,11419370061872261422967964290303653999777163399,11419359166853046860616916119384226345487706248,1393953442635971229416911646538361355643017,170161711675704613444382401396928751754,20771713137711778094614534288320651,170161711675704613444364538743909001356,20771693319788160820847461108033677,170161387157154584894581973612100593806,170161711735163216163099988497472170127,11419359170842272370527497968508797301361649808,170161711735163217491301647797658331281,51428270755451887653326243482923667759482312924266722191386955,51428270755451886181422614534796310583189543564353306333456717,51428270755451887653326243482923667759483493515887439602690403,1393966071681323236280890938635872800254310,28272990846016885912350368919293448969993209859534806276407997646393747928,28272963871249226791872109663776496854162451903650241378216700422868871645,28272963871249226791872109663776513192371607685530655547753727879988292068,70000534797267178908582757944257186476842664076041278474072020723052269752582853671314975228768987647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2993837039545874719649985649900949373092320174866250266485865911487314824233452464913381888845193601351676186650372782245642171105275136959148772165517642830776688777923041101591506131013541396928598802924571204446184818597624432358370735761009236827486472968709110695375997931949168662660837608082690601625057739910175784354556268599750586342820179407850145915512109034360869578157235723297325885002717449961559209117106965189208156005276742754119623953694545479298654676055821258436280646190174014927861267434790713557779061727735753933873934295598008355480761670674280980855617624362670618060924849135029223301746687685343896125285538120412690377843364634392916938071660101344880568543104692328048075459816688038335867350305807193859975526339727412408356626741424797089533584169401540068366855155340384560293029561286106040574974219925485754232526455236970440766533057717037167077775081970193722040899680567236627935120359940350552045756924027437629773511869686889342763093491528963755433606887071078859108956803318157836223102248362411875312145178041697672304373096697545458135373684954976965064691352409483743412724566700396482300282504541564915929319786173416590432051506470579492166337664791884683513046554247838614763694505599627002370123770535307676395648736636103549304482408522488899708762470183062432530150767540551788186832274940309085362706908098115685544914318801687075351576398076582802366179861275913633435092198492968087923571524010998291786119245221363403053050900513942496983801737470727208178698186770971853397845957608001211817811968145258948037858178515156052649508890587275889360784729563148338821161748457564651849471318069063696105144219867704137684764796441834197956491508125775778007751176444309749100847848756637627535338169795479224642176247804621887890568621968186654919769299642492758908574685204323343181624340337234746074720456967079884133484879370950603035722291205852685850190624714566959368109215288637646408949808283362230375711837852871388547176449427117247295197824187463762585483564448578898005348995239218689040307639084979390312177386552216421731017025372461700554842469946508043552729085544483310609789742965411445421146084619779107685900871879362028696662424513830871093500996086022713981504847142892245063434686678654213717283497523974843217921484415410707269408230518155091419548643087122299299865825528382456587688672684118601641657708272113907753790814996955934117847247626141074407451449066308062861315026112363362325282691193729167709705843626112159223338106674945922424227670566014355360551476113404408907822130894837342633658803627213932339393104996268018755678417139860428044618196603356595604373465333373120744783036113636952212841207193092127812830417390151143461166112260580620587829069887731521417068908723260218893675812639107912590015706558831454237037733078947861930045758752309623592319180295333561556998566137922118972129076039590262938799239547386097732267133063979832267119411948477824328239457118594214272152343077135842974681198708222860201024877441074245346754846755702698088163403232153897217914970263851045455402379078771904217811067069110173346451800702305440605143387679163468068245702713386857238607003026374437140889776966021364323749712632848551819279944886545815363485113100657403307771113649190690329554517440826630776915334685441696243036533122925950)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272990846016885912359348384238134665971026996962321307692313262599088647,421299992073315781233789170738704211950566114170254431932537285169,28272990846016885912299473584892336958615679874290794495484201381087062612,11419370061871855943167169556568575759758043745,281713514260855157166189155,170161387176995472346503745526982257254,51428221688637180504801700360273971654834624203306605227190894,170161873994442459095257245119217150597,3451289535064602879867200886691472219434430897339231475618229028170418,2794063141237998436845799742611987497344514097179877143777787149816980396132838082,1897366487975900500702968810169001160253298777628192213756897109653974117667220365,162184964348604983133475834594697685967,170161711735163216900501368288514681816,1393964742534457083734110066594524107385818,766340952447829934677818634134476044523434796213251048,170161874024097409450674314752401877993,169495231389103773775299868991680424939,232135010050949497161690092,170161873984536520929443046858592103405,421300394028676836376374934521656170933753754682601830807692553201,4697656369637070681040744049654160664045269139310115018509223600889102514045326141889547644196345661914786815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20596930962055042845793174020623326030366330758880617155480122666133864856604733062201182696586037084507379467897877012194946665884409617046228015088407845192541976772918359880645758704884332763263754450767959024693384012509032351635890299218182092567328860519359651029905631966167708788067049537616922744838866126756085245200660480810622811379572133365891974459189976399747378421493550930548048446783417168739314650141208721170087918674825810866447468368182681026446755619980779185800120687146394417942752359610219329571521602895024264384903728399476342843000940870148539861604135725451553194510370154664611244081668328704937983490057223967161000275991206799337896528761285005469825204122069621140216792777817213751177514723898436978258038016792677065896311004339625401419404622895380887363915373922012237667348825233496555988374485821921340515129982757183884851189944513479675505481401764652794462102306352721948194157835877661475246664922453970606750836061238245708570909640692699487616503900631683484901673170370951262558912079871064047599306985532557666225666274645485573788789440719915185524042954118210416540109184766211402279536777600144324278328186114943732375184939719418061649258043970233644558294252188675000105430480925638164548712799992513697480368457107811698855643550650201977896651891232429052551866637369442676683577187219798193898983612818666666988853547523334005585932370286899916470705193241979825052215606387062775479961963762709448034308280046204038541165822876494861505359536125941699667176032356478111344148757691106563600892042225699757535848988971210079491900140296830228142670164628063152726976626632177316102847807081596391120841644665000722724929396249116697770909117106087456278432062487036388518025687080461417389585373953759866041408364804056577392242340142849913473659314531995085214233782708624117725163336140606082303772605586460598217662601641328144891100151487915521089184700213776605579917801757215653521603872140429154203051778385979561959302014249204066974212742469471152031188747680430710593605648949198961544073261084352186289936868907871251047093287223735341474813116438301308869105397565092231032214824585104091878529380156310482971918940705900734419139661937852038600591009202074741120523322382781839324645036640802747474672042231759984273684116215178162422602504838458750342441942422360094205497088633335088250149250865447825880004803242665726768406298063602864205904812094529624007542963539088316498311187139802118949985845864144422921014874398475608237482389715066236145001427730831361256673606934075401985025536965138075066435193611822112152619116058092660990643722145092861806697969977384088310671534817479451669947344149205089555710114381759656401162846522759541139650222691707631004890052658881409791855272478717502260612353170639717676424430712980987154168375120685849771538186241277)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [170161874024150607647009529691941907502,6277865082452622999111908335676565121632024820634836970586,162184639830041651381370361614226697312,11151712112845908795969853706225105007651335266,93181613428562370501418894738748869584379338304618,6253330184733311641746182930556862336614157718131560164462,51428270755453715377975455874144477165022130950352195503959199,305894244352561382026783906,51428270755451888010312397877823013445195433598313672456711539,27610328825392120376889635694227845343565261664668540142867808393994710392,51428270755451887608724755744399760565736084759649906829733254,224372353056440783084349765244689175062978196052455721647656403291726190390683,70000534797264193754848008708426135006040317622124195735704279794529651788758438805455677178266955254,51227280873334923727628869029042040061634862635551866518253055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16696288437105460712328142209637141671603023245735756825036344673135616989036224883988329343413518349995470760004649653329620156590510337811696769322809072915944470823635336899684911580045731892026016897224494079999206054477896586338614868232395320286965928106405571253082177960716049440919453686547260040577605800641693397443556947610559915444462293819367193501825757855385413487107863984257287784233615587300723571138442577642453641463864528262479739987303777857919558025957619960545562165693227478254338791176132127145647493453567090606791978101154819631942375004006470525217089009319957965583855415336369822242871880160445218108596366358170024283297334100682521125595932589500048088443951936292462234383870802220621594527161111403319464980649498130794265588249816110377740539611746930288062310262421262396183609490653699802219615481723268064212969993583704441410942391216210362656171235611838858302935151476353569893405005782886318754489838276152330662518461758985281641525169411990185222453313816252284024856503515868226001900321108020167920243700310600495225148318591749595608503802748349556408486265223442082502258661485411827182642034358308158123427307101452111155619261597849361698847781160488691680754940689368067730165245727639342197292020083825008275976484409971347674945855735634518872492752606656682958992572983219783687948067641837762929617524674610117804458805187575882049788061207738799714729316772208559519976921769625876539217061558875382462887346031505364973947828721959675700636760055679179008173846103509133730079168415665914307270655664651275587231571085622080031471376359358341178853591478287239571022755392858125455981211437515982161977061936844393910562203037560693413481383602943913554333015757946623673681480459679769861975087816189146384684316108589107801825512008543731008909054322206545948158496990222499021871743257094898662291440684455301227000136137869241927136509376100809552769515320325796677062318027290182819164476153981436130589763423266901376196129074513759108456122017107490257491650480187173872284694765101307126661433228675422298179449585022370676997185054677006091160510129020062200865152070346180823036614347811678632069590117350854864954618340037256904985566417924697921845909123096247837295990060741375518105639469195865086493676255918578646957276581978510193474220862037591703307571558696151134187383697961036468175391818248396216844178339265546451190901883840642626926656698466076187060638835342102971507981016514774651882294793092368811547552020829186699398675368080408850257830277675536528813244028629667082180064895804935678826598651427018955125459201380667025235957300422938817579341271184161422414277797613976932219044522793797079519427693156002278253810503684976513895200009053111399907826653393063434925411101664164884392559495779715792)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [156201653228284530793259815557973159512,162184964348592895055781237046336564826,170161711675713079762114695865428881064,93547479546854240072975907487118657635796913139445,305893210848275765781343990,421299992073450476878707414261817096622135999057502090322426900222,3451292827882847083797609620201393291626807884489543862430732118830854,11151712112845908795969855624776584860348198663,170161387157178765771815216466551123721,1377629859207339766755326066867068328750858,162184964378319172034213272031303053069,162183098000440417124458964003361664786,50222846515955881046951906109259184119107172613918930361134874,295011108070923909943045915,10884048717309465933990282962537125348414336797,1328619228187190665770298213200332681391902,1361292982525135342608057955099587144331040,170161873984536526389877519240950460194,1393964742047530683515466000536703764279076,93547390327541225785480797438860161725586550566694,28272990846016885912374315623933326247087406048632045457671172804790103852,1377625206341437127779526217793791770767149,168167139366728703460519820296217177910,165508926912646267194763944445656182585,2357290526124168016922218377019,1383071054008045698544621933253134452272958,3451291181574771643734812907197667866317189438125322781234682659778384,1897366487312577877463121348807244758717411503802661421403490956907936051918319478,421299992196071084293062841409909143812176217102311282435630739329,20771693319790522598572863237664644,81122663694172681768923191588817363295361780690823,421299992196071088313842806112908987640658372682219633179502751720,20771653705709265466404065391947757,3451282953047354532883567277652094580560510735216390388205470343802872,8564346448550560124462738208572595268173311995,462425349768751804563846202842894370385469651901159149336413745151]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 268216071271061193252187905095545351321330893775865550623308648605633840843978917869783189727664927770742532616134461561008556812875592890396044604320777373095325872245662872365752827841575628652320783085587675566058726413529984587143226238148192653515525289468476364716440958756777807994995173319655342831117222907374489472417092085270609774673585312163320294327144264638646174004095058859236632973481799965573315919440283861865549179460106884976795816411131511146414869876001310209332768439376351914696446912356413826848325953903013216849108372623434430049844617939494803989347043231357442422350041089102566741304147077633456096423058182848114576906345106669707921074039644581272646065724311726066994176260085636486902561943360102763334001220173840188277789649052916044089639979762530965487518605083200412137100528372048310919033338925607626101042603864147120985357952044341594384272261992573754545241278221554501573816640663322359164629090855311756204639050994999760032707780680292726232532922768361847106332204394780990144426118003707110316854414248728526471581639775964326451065299131837060070974545816750378692174328096292261694723318892873163704490781937304405905228718738884130805566047307617732508947455194628732002845233027371939660026487764937094002477720022732889926916181600370011859838301116672822077204469767095332939956082236863686960856569484343261435691114556306174937130364234910494352102759796285348728961177033108068315647535762790175708346204432653666433553470867478583262065920279391112355922462724147733627771660869696704583810191588001431908703152666023518788474731172582354244045673005231524787337597918636186972330363512042056864560039097762215707388840157609679143190598177509646283832011297715573025102177754283233939759864315630663113718254484247070771326469831044870482432053989613993580147417476530309192638128913291631976726291111992255861413657897522590396086151126006257480626947383420197858517972572582118687680609146857918730984246636022574164558348979108372792998237072075335888012113345420857112566512977372286167936264673095566491064176504642172008804887496106955554340422149141911301632756741556366583673224664901809031747176375207159655728230476265822953377231568111017976473370448724395179318210248777017086275847255507772051114036784474322101388397310288140826062193503764245939496934214198710867476557846738448548112709216582726331299056328388869010427431854804972124110762543528645867145413949311952070796082747436893826084332029786801575404841822617106497989315537395101550002350429705090807915516351701499273592272857630455253091191525848949021907416396241749905378452296056306479144746965674811291012220803493763436519777020304130745243765525690825738755946272501465031054894038668222815508897981071671222328508020902936224699738431274045370378259881323023784462508857471776293408815140634791212267232480956813976)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93547390322095377144920383779925365121348879167800,4233221792616835796845397499702746833093842168632814026782720224178496,24340010744287881575528233089511745,10225384979066009498068350526623990544076619003926546395466,7602063926837115376914396289235116449759518863597299872080,29856974740725743968921741038104913,284125314881608709615464786,3109858921414632362676747088223,21203890422930897074604391366527373304839040174721031345088148292061933929,10385851600773387999962795708035437,76740315521844005552883204674977379041389973708703104566210938,368631591816022554503728435360996731602427017820855464061773459887,170161387157125566394726079694100246961,766340221295554324102020849629723875673011905458352565,766340221518605336885187411786542649144699126508695993,1377625206260307497830499632708947340702138,20528284597506073771228313843413439,766340221563234055188270768885770988661287478592188907,20771653705709264871911314071499246,51428221703621958710273980898139168169709226775897362192577023]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 833019253539639226207321261807471922038878486732642673403059916377636277580152482898809059440139636905265125750688160364750621985356216281997802319183867066590912958531317889550359927985678212241210211614623430250424847704193104476789635128635304194374670552646147924571800946099827380757250521798497387612474344190641565514799451659089527563626868764660665408777979091598626585690256341399145945099376237341522455586488026826141599073132875858493531168934035374164735002111197006738585277226033358241912138693173394939994842990134780227253563237270033258216378168997503198473149305717973282585100937671072122388468323771461146559810512612217689807008367000500979965564786179870965378822701562097376581073192917316937792757122342823803965739499720208127191554081332546376413000131134140491411215785385085121291059492071395052429845464758590803234918861027251363289425601238554309663138161041141782947793596516672443418835375028880006646933386030691838797290339169376370752205023002343374112687319949837786152829945466970849298030209581217004759848994309893432504676189150701435570654610428815690951129953680634288328362238174200477306707782224173742246529541812104406143015067921583547312241669856270852238674053490122735660006413168403380902099183028052800160476994831875751230091406673649306416614603273722558577155954637438202928003290543002329900186684262008462622631798019614804110116066114549467818471265742763442428260751362807747883050759261949458854019675699317817120639350390399085283182250021070249455523039872383064520316565841157689996855504333402509268896820161995651447496255637809330962846303419578200745146582075115443494940437878808869349328408344584541724150997189646439403930396384520736233327568561246703591733519783689107710279317809460959263693325569361879874806764088964226539424683919491536330811397316581678511440321973589027857302185837832527160460206534817454857385081765703295330214679798327054787366393841356433453059926783985087591344248557488749890415881258180752291462948624447136997319789156480429010491982025859211034722915092197317962642029585778995618629476924441264740025461692477936780394771495081066347402490084972857343844328971845556184761006281415592240972489178361886143453875779318515445921312650897024100849747760647432947116138420014555966186883735827707304330233916510799010586372541643601835167551800459960206039337550012995750469816273384564992231720819179937369501217908489533403808769362766364304720069615461533628193508338852771562771767508390962090650740649653225807949409624112318401198221849229613452061061466885538181290996650619436827115223894544437775769330205185311582862903873958287892949049980824280590990654689297452921269492060926937066087784317809218681798715179636342166928983732417443099525840632409847914162975910547029528698447440183489555237361)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20771653705703804437438931713143296,93547390294864812748125912870757846567743433748996,516727000626269163783001352392620449195032429242325238750946407077,68463436490489010178312576405000696488,93547390322095374467543279682145212933705334436827,3486193909219849949115162047453,51428221703622690130115005628830600209479340523022945314845688,170161873994446093842952680705628058617,232140471170096582067500026,15543204036512375739456084493806047275561780696442019549096887624626023735694120629247]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 560655441664294912019163490542243233046323457972695588507409108800513959381255223964848139411869078580642046221302441765401538685222258358851252536407228190745296302812269843124661413547403877412843887831507020719710535321803253777636566940467077793743649191814024447868236807741047513115027611341919469034753347597873016481202652283762805485535827236374750762344542276539437066556498287366432991855211961839268444251814072438549548880383491801569362138194906201588170033418002832496022428056245772656183963697840699915276319729830004727084732632170257994294140138365408478059325761220568273172052560096455590777961691433875783314608755464746076318104612848064687568853464841331864988655706353822267703034753763622556322928393356578268731617702686030866999431135501668524117270069996544303734104609151805433720929639215803495006522447281061400894970198243635758083339839711258408397167115578769404417656492835703850254445873516372433295785127608464111791787507979406655996029543375953574069212611111604319486592411196974267576797455101653278953664256964862718937211997710055278528851646220447168467218333090056921766288328857066397925742062726904710721670827413304772372839261730572340029058317155953107283272478373862580194798026017440661687946271278894386019485470536859117039698529231769048288665892490385876104557571576899688596145676488466835584361363455058170818944431210825446265876640612179002649349659594572684877909382084775937382654729439412191162250009000360838771084711199182299201947690348442987882247010319952790534382167605978446728495241070973615619772713893286457106478902231872915845432493539136527564536278578516933687708570468143423596424318870430400852917795921252442668963056028708413686569944392438199472969371090417278806344636878976987539563464908653543088900907559471261245604918192377513271914063393245757138293392043698279138788056728260453691776513745344638605333499742425366101650873826812152099373242647955773636492233002822745047711713791573628446800248576465387888039236071019317589451295101646175308602654486243511922621466515423911834178600692588304447502910615058347574910306755526559034711306750915833205434982572166278805630911409603185072144403115851450337875363623822671116186448196591509768984004967473604991696281937083182572116156887374435722678629168667744014137718130595488100786544778867814857713929313703366561036664141480863561561802203208642957774720449080530310429315418260093597319775908191598040217810622098471500055303813699693200875583871130807039530812627654274828265247008005140326905891333245544094789554406124534551527964410872501428774710731054568260588852186807534197814360389233669970370292775344924660097804450310988489619040719472261259627830785722077428480140616966612706747483039197397712954835425773083306485000467119256997995059260638545820567238)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51428221706615112413250747311871331548440608750671755534578738,766340221518605307638520205281963655635550686109676659,766340221518605307638114547177907827206727137668019513,92451130273292455971986576570855997440861612815738,766340221518605307638114547156140815890988133379913210,766340221518605307638114547156140815890955148031079932,7870416796778302846392534808966653,170161873984536526537451465233557108223]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 32008362120299367790698033285813902814496055273539090903655812302041325683190252855055390219684026943120766821565114775312523063467343241344660621215373441916950216239003430997571312858856239824715314693738938268686487678682275682008651457864911284173491072103638038205182162768355994384942634444208606531506289190988659603360757521215949323652890888755413703094301184102641489872703215160992791635858161455240141687100693632453877552350345492422128067244650851652165669185754550459212122786663023756013886621367898711849871239564427712778992262430074845674557943507437966469437298778250470316244275549952549124259031875222684275976537457271688652330130442178393170285963709022744320432055182391677304738739734774734029041188341370892338372901395776517920860293082615698801012154362443323953086772418736903691248556062492390663125540273919683215184699066299802457775782788928716233453216733512654087742791047566059019086652729565980823072168627217640091583814007905108204612840514762102615025816396467293061423562855766630579215583334543780313080227602761711953261983962368280081138326546154741357344966873206666279186972410521933746303408305939891908075037464735181028324855048606508773694052360229169042731532082854297830289487290238189833453048690006776994186647474944996802407649146333816507630649486351255450449728584852963079113940572441788749805794118473786273669665992955177845802969681299271288150203854524446325064634394608194002149871450898718847969167158603472974572022982690311369026567825013360982028321663477293652172607857602069225195978437146316089062559250311269798026570810341259901313270558822022840235975894842881004177361734303929043757909879006081663173785201766200688166338899570581897589771162840316343822324455938782048172209051972364344728518827754458642429688982793196530611556892024731596884862313249436023846319533258326018490864055781850645609762150815335955128837708045306556786259219029053761807240426593732733179688161074183011269359894855393364204771845621788026725150827317281808385167621414421117954614242283907207472705545459790799387747067638496933804317859385882936113711204903836293178475872708634487417619153650198609279082941012984808016142229332929537940833582580969943219734432070339246693197802771584268007986447638083871790148380535852043532349541872350518895842151644953418570581730574908178061042026664051611922322086535322239741609952652213782814193994509401570590898615565671300407078542874470721586327858376440527283576259856298798531569982679187007432759083924027921859264846188245954311036646066370620577913990676102082816940787324319783871891801701707978316278303323867894097767546580360115318034782688545909002176428495532517663568119184285022351151782234098308649900196473973725235879839855836724514335510659711123762579884554215447738104809706871086774875459461702472581212)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11419359170177658016057529258074366813196433051,170161711675723961423251284781994882719,11419266597421172539294777071937665004403177124,2156265694972424664756425217290009719977638,80427705813112384330992875984885954215,9168718792378057743943612610033320,4248712981639218249496684770986,1053660842133491104067797110923852409497521989729924779,19960179040058193123444214812653228,11419359154224650595231343345338743225113917101,14006555826428095419675884380261888324557977269,1393964742047600019038588654174119393244854,23041728536384761556603573106816698,430395450176852902573913789,28272990846015880300904702867035610020061550260454933739978034367672792804,33507808469375222360948313726891751,1393964740506008098660226650044201711974121,36602375751213969356523,11285516584037741601645410654084225324525041391,1377625205692241538749464027803337894147827,5709649626611084873778293721773074691979425531,6204272363012183426665916869698320369437798254818984212376,1897366487754990664802245321267378795575412424933488254059183024031123920464558079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1304951986490144517398617763915572464586770232841845232101594910575760888968389034252734946633357008746479324317144712264323816190780420203080368369611590017681098232925725145673931236445059530832142651761450989847894668042587836954096374580697127376950142279960785799241430042411129591918943654816741592985095217730850070484989159404255123222785448708596211248161760894767871174655827082612546339379807452896318894752298064380129527530182135152548780254114547140477647763788784930490870611819039281418185124168231396228283215026788117697247573223165760099837780593110779829260546685679165665918490415111759565363029883342011942175651104379072454992370139039888470626941343743892351329832072853962905953452909155444993417890913967115108504036883518683285427355623129015438077209880254368822278940797639296274139117329335761523715518945238271075209683596762040396429262164634690225845150002111849214345294722671832867882506304121009318246173625002050584094842406398457735819081665150151750906477119872077009781723634144582035362860711837079103791815098135751478535037627218035225323346825272794265138441925676772400282664983875688491286006316743604598397361751994564957884781525887404581028437827955471345743053923237742960552631357624305068308645512398791821955264747530985316509345220752616280351510078560636166044950129896318178734836199259004690514130422132691964741210569415087874660223013796317335757260787303267758850590054087976645865277224964430775495989285512857349623484218591936745882449315575515279898395266037962722855606439417713324348956455020534059586261468814828371832227484845922280173563886011574308975414739679142496010102649047541439491116254807188733024166756432863497509855631836803621215145052058662876848853247018941541753398039781076182423331967274231819825851697799803605779272692410928502790320671701045860010550299918219593313948825249195706822199004856471177441489493921718166165934558299447597678734957283768004380388602576337899795760796164057894605092808227044469380869473995591915730833710809223435293329167567840261873827927533187190425054364230859266549068089167311351608489195565023566365614184678605586879329414831692550275871482594774534410294034100310378150974739914555968825293980107281142222326520223744872464433350797214383890534628493971167231332158311635827928743372501430547107571490033536310163179798667526729223007498806215981302139595248378916427167599458239141418385724944408053598972863893023532741769850837720483646797197248047652381212387221778826798124992451809676090926355726762724958473937611298391569327222920668203690861661426676670141052458578096835791602038424170304261949387003285191951697190931651906702699148118300393919803634119102475365799140888930838209988675338623725993918597064861065223489406078115294346590481550522388610607046300216302639913090268227021819674624381)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277859092851218301561313188123003031893755941183604832288,766340221295314734077308738784546268541718253464893535,7699832327718712389158024310951550996776004160373027485794,19797533475160214785915977588947044,3451289535065117828300851714597701163891182798032696010698059531860115,766340221295314737400460105472057900923076999287584930,2080038451824710703395553803012014609479846,33650320221073265670315,93547390294838224780329602719790716109663952091378,5983569060981107910775874627296520198522007362591692699894,93547390294862818581554255880931778437223764998413,28272963877841691271012985126321664566891215033271796665734583458349365536,3525799527110873133365844916597,3451289535065412130304614182346127218197681002946571662245215880526276,12549966924292823320505957310676023409347223835380337922227622682922008008015147130171447333927423]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 33165621432130795377502642707834176126906068659383763342872062634725004345501156346049328027409779936345850048984877113656920406824590324345229369230982806288468081279939875398974892443785412228942899653592960943779350448486863119108724476080947920005069863307155734274388791420175213421396641442966472235441757953882781968167452528964606499685930482755999819409198520637497569137422734766557035195985797141852013880478790749995050110184219852687641094974819678579154987540885885432185960851823422287071678353113450113325812959592742727645005526669017060230096225653851804885538318769218274747934561066028815645156058732158374355615799383769522365220978955416575808585307251182388811488709558892322799455656424213736727336136608064604886201396136214012170895874821493531523076650161228827252387121851486166791287048901809527224086416412991940055581719926903586893227791806286406133614099107127360149480316047679131031888562458849125084141317097431010338051112723819440291375758431252635714137882651893406524686644148414306401185598456844720431356465283506681159597600696412139361278362784327675079933571947898744673749586958478392640614627283153200733132453738511848552934899798196140192813513308543706193063097225050589334062243450875974416261940916394761589146382239696120147710616738348934288733781018932441776621744859889756618448224399976523136870935610268804393150246451290262334396589027322950881136902191310516469728406758217193652820880211635261141646234895215586740525387707813304260387872521585853871044722016639885771959512982659009147909889622232836444194579729419967265333038908054032254706752435576507099184300595750019056138170641865299008215623984417368938737626927400201916835157187928917453318606620182578961432957564653237593563695241705141853467970163762385168122932705632568982889602393714612006100091663696171028917058572079348146924631354610679708617738779775334938039793580253140326855329509653829216606579143985114299209145072176686290340842262890593991812534068557915980853047977583673771233520610400781531098486422630453346946944005814746998797828866136936389950654313355483682116901530936201637368510350406905102590336072373936635553919926817754595748390295171071461700620341854838824707684637163706207214448314864359344686595437623248724545895309108372706365246316997109217145135107671581684795606590835160806753729816872444965389358627401720253026244769733437184321999911030504964318202876787292587116238317874876896585399090815643370486429748327251858493090611093646433517353573074537056408637909907891856129815245201096693122437728152768084298871537623014057818771358075097185855746975100653923500622015664701662537849022737342341427116821076990426936905055111833590995421018934085062856999443748130397461993026236121122029839700815666554338730451224147364410624161462871157702400751050408)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1045411241832870181740776446698096125164377,51428221688637180326390279631189508708432782957798033655249774,6277859092851218301561313431541725555740003951499048565616,766340221295314734077308768498743582129417572395695023,89161814816421514957761401409462512153973873458099,3451289535064602879867200886691466900493840322327951402168631614684159]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 16464507924022450617103687373737717183957891664504203561249659115753725812299383228419400122332946808346218139684553435726693830822298807283406481166333369168633991009422147016299586029109118316909254300902343699120667407808873061746430024106173514892252149514679232017396557144870029729576505818454406392078423061751616860617720087601784474430813320432597204019613062104511172809196621156581487659875335004881993831221433365704706258076523287186243406607143141727367053818173183480532661447923945064579350135948644473975506899622213666750264444910445720205236878791469335652042790740653741090308961021072895272899331656793265493642286288517299057754240224148968516335281889851724851036867966918759591927105258564848245693264757036043512824272260739543560478190275636375637451827718736386869746779646599182693893275471772566319992880282901972663377469213335096230276815426270832746062668967097431341743741263943830918305859098487901447295715956910740357320444727901691630024316827589476459781596555821950433070236937963593714775842723412699505099625774042035104416316071301663360161282205517940261746695377921120391154911568635822256201466611670381482524819449211748549668985520160746025159744385282971584102287398431475323311048606996175913218443872946737044058389201557156177062394609369525762238698824424943433624916434881593383338107532111840180946030016730921790058929115064531489086413519728884376551001187915850263630850902924836942403638622035331631317669188278690947473581369581414618732853325516163520504676811559138296360849024601063462868749170310051028999459921598878596253350307468228782441514380034666772687857418339644825811947227287931433031253522207009083538058157192461367661104191644392407912736903592220580745516249903512678935233782608295680226514886988285001368450695216718358802897963242517296834461917710879065536875638221055197899971338433869387992560007985301016281306214672570675647193342489007812089331068938099176442580372704082907047921335185358895790626482115084323334452703266622546635226437282160346729417171397121206637731395763044491387836902982701009368042970272799108104264233107734736778877738729930561856169970039390286978927937524128609468312893132155028867879636923958115777126306188211965930142789209446812304908927506096984602697291346538320689492789514676684137420175027538488155117353870630908921858159340051525405606956992431116072224455776302619422214858219117222785538054563810132343039421985930621964901594119785856385812808760590279650305593013378084768873668782197846056293895450719927259190382449919400152471217837440779458077509265773177307590659978071123531281191024685553647614932959369412588670698969300760511877525332187586335423124104072519474939222549165404446398897718525)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28272963871255856416732520748850033999893325404152851552798496626930793493,2786652447526810246419045959274771141258655714072940414575492386845359006074977352,766340221295314734077308768498738268584399025870912773,170161711675723959356621464566734077191,170161711675719124833934626780331654409,691163342296595174885413446953718401680744898147110325907740343673,15543226264068613458953481455622430872272141292119479782419752612016359004091643248006,212576762050394864215472891027126420918452435388900765025401169870383628276229634378686433200781743084856759676631717828392566193,114841143780591370471212320622574381241321609296285554336324651381066670112619903613197566490608319999]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 22079333588531441789852264294171154405556010809482263257064502675847018166315992459663477777231440491351152261816277840991805463040351019341956276033533222789609842525767867146770775533313042517112973839081276384112058441885009249000255993873070375814210676138348655144900464139771513509488722026886679684571631928501117561857164170537030767033095935568014501229145637399300183194419802805932025653158291593944601376455815455037572571577590460595131671130480403052988961427888661609244908094619649051815085985378904488060088229370317858496782888469360910365064320241101501135431221373135397401084123695014319948670528017226689959616573480287676159541351746334187864135144083179071532093632306538587423368163549393873262028880767621631994773132245572082177552892311239297233268578488365507059305655523118298412704664533765022442050960164059227354106116730394974112246868067505656663677570322240552363727344300172647081006173121452205840665401892881936242693230678033209886199010180777044647952453470886050256506212492478671912161553887639501813447784202761608957278943600371032473692190419958052921405761331312137809179976873182476766875603321266825426030509609448786777123629810441667783593630812105367107067346375475691394740846612512692275112823544938397950588746610998755283340003780645958156757993811908268429642589533465551168443180936457541179733301187051294399239291589551762245309817323585510285331973604658257394570895920753287700883246115955571762036375851803366377983981035481364891274011965156025138393226568921198889300084126024923055099337327737080813021587662220964587953266261753223654846613992205944549356220651958409211946448132263619709837265261692048120908331379262240620071348183186066818330357330216120521448302635660277847306833994488057907109426918682661170327892090668255085905666912878378356652314937490581488780426436629286937891159445691299253669457055295936304282629113020344181200756839163719696274852742162832687957422537093738048923364489661920565387624214095790391600541523581511422322272466304084164893019199608954690583573221992999830540936182858290061349519358817299143026418941102139677540737110030451603756053302596819876937628468876333698898835556762458310890808957948556302414368236174810042012545308875358885426815955491103396603551872583436937253873019998836541239675258460549443141463601136089319223039873980643352979646578427446493982927466886097177103220996086415590644025900836716869211203929452453374096125986445295190684805984449566342985869412357889692045878101246793819176626888107366018654050382519267089048946908576218518063949157560630520020306218882167528998335543255761965308394056530807433051125987735415986055123739993966517832778149513797411156447283522036446678259434246433407457398794695633164446981445832)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [84370525182689840684254571161342578330163004273407268678975243,421299992073426531635658371837279101819893494775798681299921584124,83563917232510497658566587963287836971097790375402401073610751]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 216735369490618296418398326675887756425346430472779474796873598859534971708920669598692835248481157386806653190017846496673402333346293558594648451859224523486719626490711225203949588930033718709075661141109593212489503927929945901629959606311331424706482663725819573674764510953476362836085744661756797591282781955341376474937953979150483841968417137112705349729265361087718322363455638395794853260172217397400335955610891412248220675410109032053132987561504147020200013087064394455154966997865474889937127815860664128870733266133568858619400713614272873338432579826528684008243940355797998488007328715656166251772080572735124525975409546386408578083609897092227211891442169562739727932131072124140126366405108214373255660755194436434885324156855127109261247978635817327982605855179510648086273093248564035198192787547941927710577226406547380420567272872298857696595473299428611259274040699192409085532632744248085484358674516506203816336133079493319428662383961929212897028218075835068830090687410285503446145872800669437304094992224432681844877608818860456594555162095427476910326919450878001106229482736265759716013487860910371264091134552996385209024900198641147450389865639872454229200301785961393846157684952941906783263290616442081435592019077190489689904721314268623466605948635284917463924292933026375913913416487421227804364343153154220420555302455608983361650605540659285060269507201715366595599968445900908572194338732394619136774199629687417064898415813317315936978890770738258641592819858968715498355129522172097700103098959676855773328482133944203745217708332900767375478470758302164510779258924914400756361422490019605579668742849451923337151845456253836124714665800811190952106401842923357031073498766176414561824734205317102379403962365461797978390096876081845143420312117427234981679342542146947742055278940268509721701420946929710298501659821634111429395647118780768777377001267200879809637100674467095368987297405203573313241871002439366498767682798757830058150964664918385631421913147103753987519965662228616807257407219532206777899097147710731879853826874474118991024812728691505600752438226624119457326753057436440567444158113733664583560201200751717329901952542644825678003215995495245865435475899743397702155112706504576924641544395226099639597439951109230928619478963985957365788350057767325409909130198992201393132827546011057255335434513360026567912727079245651790008343518270133194743382184683596332558346056001212685837846104912304292010462397147839317252589518362071899416749750744122306051167956845032211274698467821335002560290040397954348796652855766600623309231950440123726130094692317790094481396742957976809622904282844729717186687554202827328243488255296954172193972669122429)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6277859092851218301561313431541697747347099810644825653400,51428246235523233977624812859122980250986881237120111560540316,51428221688637180326390279631189587936594706674084102647038264,677999305838025540067509859167221825911996043274802882898446532963,51428221688637180326390279631189587936594706674101695906824652,51428221688637180326390279631189587936594706674084102109708785,2505885650621572507310127464946,3451289535064602879867200886691493487893857870649670327604176491364863]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 7435068160956323845458960948301887177172153430568256682538634061486703833430060415949168524486846436250134097134464522034835814996435302914461820466863338091141046470020109946239228995677577594983892947759266380607251783649617358331451349979934855008188469088106228030079727858318527614810597742336846318024306563086079194066247035614993704074385998265157013094158500381000885359924810048115296330479508067646243095953089601343796981265269868583203628706568964407950969554083838183824752255912709042812977674725779627999290305282145124507573970501919096078176156757961113927943866302958321509016889301054191915520898968651947124195064580563255954761225025940456864752160153146096784778457021616186328781565040316523877868146882365348343179762669622977153766087543380040329333776344536866729867548867208841923509698229032543207133581727008229397528476201877917316459093301230077191890063515476035101261072260419334524792158545175166258378409806621228169938662193976963435565770904349335942144576827776554480794252010721893097092656540241686045351035007206734967935862875163840590592202309901313742656561612171000237004667558931843306509877137588703906808827786229411778644592822791736151795716438166792476436617672190186686078574027638507882813260160768955962449715233221654608446485697304627605467741344540938424046960609069985122533153240823126099173231715765407137956502800602173488090030534786287151756354547072616706377984841986483201440288813355613182049454867645398008943513140246123485776901140553031198976210781567403886066239702482454262066507598690697609891690297598265637215129625313046682781093743368074455706731449374662333959617679583626177843225608343883718538003019897479061809727336899780920144613815716410681272810202206441229650222558441605203998184803331774640197075888684775734466226952922095789422744251031298661232316054037690744214656557825040604241684308358850776070168241600565414955731094692537073653509462100440260909345813824368577190586939695425452516437441359363591026084270909111615405675421144754768279573072134227541257347306870828531563150765224318657284916336466802229895774614547144763337401992337195189675949346743600292809768316507017134913769686633822553150647128804566251215898192008031054453245096399418523794087625134674336022419142071017660357137561474644171895858454070805310262123780126765138153201857993492166546848353296334148142451315205100295983460598246322149685216286764696566362242085887314759886625836403632146587115412684707232577505476044449934991797985581568011520715048412388543189450309635650440012553631166366593222717583661040202978686977906481655532687386280672257534661197955037934735587281597228274275046188753496952303474853099923494089554674880)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [757359659198811800651742100410656123921163614379065927,11285516584037579342360115860732337792915358281,15165552162858574738536385749297112021865742925,11419359166850369186361264269719298424871764603,1125496570611628649616803786381251746507487760875537027,9817805463237434825662885582914180,93547390294838224374671476889276333376714608394886,62275127074130188216521869786860803079239072914136085784609416,86981799504612163702979536956606178093017943889503330098922122,10225875882120221756384094503220609200021949725280440337074,421299992073423538480305118154084146961408229382645049467211793123,11419359166850369186361264268710441527853105895,766340221295456298188169205339989068911011143024034536,766340221295314736735846107584440686362898346607035113,6277859092852645772503847271967122304182909668311039918827,766340221295314736735846107584440686452970339154445036,766340221295472631742105938873637345128441128741159661,766340221295472631741781410386235310946211063426630382,510157840991274501869747157293963698825126485312692906534359712495,93547390294859492833910353446346206268561879384816,421299992073315784157104808297075582941015776173590265081690505969,51428221688637180504801700358813321139493092629126076605186802,766340221295488985900780418582860542177867774613701363,231612120114242375581510557089179394732615219301841332311981808500047522743029,421299992073378641150006312817102192837999725070532994126352138998,51428221688637180549403190755874577326084253143646841886130965,5567650286758680433379972404623897736323747479010172761971843146564378,766340221295483540054168465613016895370516540072837916,309522350427382521453527837,162184964348589265178692842248512488222,3723869933101314032171184603935,2971192717808579287289848709920,3723869935609855027025559208737,28885518618802798897955009057833762,34156845569445014745286324091765539,37044521275773773955876,36454928037952054379301,37340732041460302496550,36454639807575902667559,232141947360030813906289448,269622780343197370922582825,288967954225904323427058475,272041222350294582015574828,288961608239590436782490413,288967954225796567529440046,2535588957566403742007214228271,20771663611648759500205618924372784,766340221295314740058916097068491180607158340448863025,51428221688650699662588621367041337073218407137131405004161842,51428221688650334287179288641311568256428097136620085470741299,766340221295314734077308738676951722950001675155194676,766340221295314734077308738753114197303791090913952565,766340221295314734077308738676950542106139791897379639,766340221295314734077308738676951723022076861379167032,93547390294838224374671476889276261279534930576185,93547390294838224374671476889275937002769573528378,93547390294838224374671476889275937002769573790523,766340221295314734077308738676951722697769306475447100,766340221295314734077308738753118772528704318505665341,766340221295314734077308738714432556005225826209415999,516739859220547334416986713600642647186629110903770134299123041088,421299992073315781233789154369258360933062546536400008659345752897,2794063141237998436845799742602995243323848682049644696205170935709351852391711554,63078596096258219533323573437578448142898618595694018464498499,62275127074128724395552592391407856938117202815751623539475268,766340221295314736735846107584436552815042958866694981,7700023937531520939126412773141904034846137871681129988934,3451289535064602879867200752729110674856793119343714835405335262315335,421299992073315781233789154381887081578327101762909116414810702664,421299992073315781233789154385873061803657434754377937924471341897,510157840991262510248366836870408539627855825479755731568320889674,3120133664530280843158575636387459295533805192465526719561682414513423066816103243,4233132926734723763543955157816464565752845869483056320050822971835212,679644810395346732590328662673817345383294991720103453123873981261,76737569472459636875430251222478379850853295148451397102388046,3451289535064602879867200752729110009837147034813778425040950105391951,51428221688637180326390277634507789519661768364919846026920784,63078596096258219533323573437578497660500337656908601074041681,7700023937531520939126412773141830289633055421580744508242,3451289535064602879867200752734558515554059351118604686037158974112595,28272963871249226791872108566401470690982401521148945476507577225155593044,510157840991262510248366836870410405629353655764744687449183011670,28272963871249226791872108566089233027637277591719897833118713792871154519,421299992073315781233789154376572035576867346266832354725203985240,516739859220547334416986713600640132167838258244373658011341603673,86178330482481204744239278514982294123903067610713167483224922,231612120033273665879016313375960847835171686388281867336640360119208996717403,421299992073315781233789154386542787335206309759715209420240503644,6277859092851218328784569184066749887632427668633004458845,28272963871249226791872108566356869198588820963510363878263473322782016350,510157840991262510248366836870413164037059752391922324480927056736,170161711675719120554199914294005482338,20771663593512510482167651903751012,85080409416806042980246706207551865702,42187652884617326291285182451364821994678379031462003325866568527584871276,1361291652080036498548589014460705500316530,1344958098549119574850375345947806267360116,11285505689019825034238516254426524452015588216,166173297392877715749373352952719229817,298638623057210979913843578,85080409565416876133815826997323121532,28272963881132700287566703128619737044777527880883342526228429818366444416,379977470634879577091472512043600226033986355882823188750157012789262008894354,5662010100093854947880962250781697769494662143408729336240211912475550,3451289535064602879867200752696418972289655618851415171047705350357920,1897366487312577870880901639154913696737504110417311980352511834758334406004753315,280462239085496410018252851426479930308993579969641152633601776501529554076580,1043088257476341873265508256148885278271391771001628101807777470874264685298181201790903665585,5397411973904166317150921485489856187315897269,45943523934658083372999628324182787798059084874555393098521067161564136379,927948316850679671296740235396512961989764138750067644,1043088257476341873265508256148884876929214534877087158365412330069113772867491856290785936325,25949029336454134271890336406806981456884943574964624234746633890957317636929702823352839027628060984613902645286227633947647]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 979620043644079727750953508206126988690655799222935590197671272009501177132320799736273778217543243557941743894096139827029294641443312790677297483306207512719055062573006767803638513294497159255424785821583247613023795078434388925527471739425780236507678575221472803006934458621532391326970230270782832940883375661087238544416050315963347072426767544258950942995081379816756821215507436805064071179742810412078095200415323386338809072769729210068198804960135171546577819657824271166921157181011913232476164406816073530151947817836357795793167188721245548307821071344396571147094001030818318742893234569508464818713837693419397889276246103027156169146332426086724019578693530887659042626294556217555272846754926614939196628974498188223894984742525855308147920393578129510389584816842087585870114055302458885601654340625578618822946052072072663139639893024250837309630690620537934476678742206459352739040240900523348746497430835448376078768721642975598905590211275246168764581279859200299985131484797132745635352077384245449917436451474053819705012340492765282908754752104978670532031408159393167184225659906094066293765996939564794118102060698089324732747564786640757002581617404196452359078244720507445529162162502311242194349730017916355130274905384623006854506523305334847089727141171788401706571413049940803168510803068232685054281899994159630189488147648065270992076440056441333277193926671573835862294471835684726798979401740109799095593129974243151108898744059022439018441196015515233968174298987762232979136231097320653130717061150198530549847791054366872238797697838334714906576628233033336750178109480391646579492186494895592966779124523126338964847853816227714655089625987551873701341726214709971199138875801248570104734395882949797168173001820437246386499733335695483407202423582108952717727352383306325588852729548560040817350504499964994898074010013586493956940199191378582345279504307353286910002162591347395094003293185949568160676914428322302001583472744242315956033575809072479409593712461834919009894863617516442437787967026246091156371720191569660842522330318897536223059415590469894971373552569478889781396050893555266254324262962922050375463609440970207049882981987240400221780104885172342014183932580048343745447957671794691262926973971221750441078636751512962832455627081080917213985397543829649579479062683912118889427746749663803179992376301119962275592689890460446904316540345090891717401636246374354494948348358489623717960394777020274155205013225977275860428243106512451742043834345198936612924342026885689517129909811862901632257495486913695690646151429118621246519476566550264107123447558085453871049702577051179608926625418761781907084331263968410074220850985888831336631200041931188164317826503230386856059943231628921851996756576220420106549647103849120392826907847512805471378267807435462330924386774089975174580459120618070204482816089206891351138960610344372944833796940739413724600169878118845385607812854541563546664579425337015956946684381333511127463598073876634450947021856448354277028356285123385797164152412764163955658813134911393090611822432887772533197037610804622495815430498134283489649390598947767476895919958788308600523409913381431613253363435757425126676198820822636047147671937152)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [421299992073315781233789154381887081578323475133114297109510276169,15577890950852574271802042950501451,309522350535486504961492207,91354736343782463162360658358485079471419916568058,421299992073315782695335529339398808528332340660483772652389844476,11419359166850369186361264269575183236795909629,3451289536271081479285556422263647242397555322352812458211028885227007]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1696126188766579169543984538307766544819734029653155175873943303655394813882859930355572327829024190996134793207783625118508359778092204072501156772502579729307033281401655288915902970793523223126011003009681313071359184160374180431437282781008036231349505108906624214717273499029582750872765178843053057437684843749640512864489882027641523241553980262997854915054322061600781536495445532128188053863609862873126048743455642980675022890943269126274820763558038853668465853084372635741935867061290575437622019211995458058491729115648090897377006860580688370004405006242837810944312749367326360681119694886398658393548746210021643933805846825062493390055533949728272751637449443217417330056003155493508086602403485159651933349094931904802520938983151392408001741243560639995776833100534538765746700244446755386070669077545100789994761577711609300901452948813718529211729672234142118875461427463176996377834530711716311581932245306657764735021548804632485862862258392333801678719651022603077067227685414349658300150222686820281511848554596092069628318124097052945095250788242198565094709568778934845509915063149623024537324499409693038631062579241955817573593970504438976634240011332015670090443587620765366483521549115984231009511929344586862040774626188269115668422279014612856850127795186306472417778350687145814980558688032897029242472523340897875229268785153699405478681412105379937762066582575687003922431352763390352923350724243151690346450248483113028248936591759546985731209028214742885822658366860794383981542228324939205420117209578129516415945295336703726810481442444350933052014070645362353754858089226758429461993778653651436608375689068738209219129957467382377018680693075364309194637712467759503813849617629031391580899816206925255378743129087197266692864572265220855677508781031269136408351277943054125945854490334325098686780401957097320542618989546771508354418011747542896005361188110148572507772899712091825632954984500192402315204531100449008831076874133462294360477594014259925699744637663873279480972019687960447654134796620441302102403961753486953034273820705753807918707090080324503856076023642761784482211953381074601766998826214858469940373936108049499434623222214900956671147247173427460766133376655149689003948691986249115947399005919057107196122765124752574039447562408328318770484105512859968021310399498758321781381013008704666819122178987265272573256852563065930662032908418254805999645232724324975195722074910062725865436739623913606079701797107912772774681695922424658099553607898045774494563634829713327243145724976934180146722209162796335815515719881919223752392213865046491642058609290780070441364929814796277634735723524083675186072325912440584327408451252016356187458933842740368757392149857648812971129563635155378890616565635080175956970939455706597218072095903304269385434417054)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6277859092852154987308819975280465013900239245169619027485,164179455379373955841808399108128392737,11419359166850369186361264268710476715177985743,231612120033273665879016313375960624849522363445191619663972817913414713001898,93547390294868134519704398522020052852628379322342,766340221295516206496454359259393016154143303660390376,15543226269498134987848880079255278574834898959709380896624263201041944971708206073853,6204290328156666260050035626164256039989426744521140488191]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 34345801458631168523603875566167913306699542818293709053732992866018112167626861866077199598375888913973669090827462568643263169428845320724143306762316240752988939006145929608513288983904471093176314089979855890788436267824640950987077485981638495918899581961859110029838895324357064015222636214752717062115125573980040126039728786184918125028030691595175128594957283907028847164174200047346664339756748497544129284912957635969299721314282339941537265344284192433432011512116073978614919094861107370882202392471444254765884091841500513522437058321532876892190699520080327591238614257246985703494334253734901945270380997504131862613941433503288697308031434302046647846223515958285950685161727350420679359481729969819904957950501679289479278049027148105310453175257169421768971404190570331447605260387933716522708704130050046686674064663458772421288755685901064773104454694126538622949485538649216795379456291363587736153695274866198629088444583292309833772853116716743137332988600590908675752252710192636479496258350535381273533615928171751645226898131487458399719862905519549207864166413947756950136148209424468601238872899540125603963608319560831616156286851356671456915758537858946802459334442282660805727092067818766591833315626999028885836354957384108008053949962721674578622681290906149752647301215363177112647328965606052629540784639362555781318929209295009741964175750720556260470530488034537464272183383013725201007426666992679394662822786974627370734446146087680996889475708765808102835145621657053615047505773351199285869039948544882929217106504231566832281457624637105540443165418024524626733622444441780305632673774529580424393695535828672914518355880703119433650192498988529716494897782280174168551908224652809428654191151742181886244674465019254814712649510971848185790391581667056680964563619001979661073599792191705134832134742120914742054722364171939311293384840479176611320153364814642580825353727661217644700736421677517281203285507278443379926225082008147768818624621644630280905296312378094506691020266702061116941895164175991127213770810489929586924309009678379305844612536867328539969677999432676239402809950477582322197447598842327606418702970226320167495172785636171635116758247571642345828590948702762592052966266046905843253664589382886778008959266447525031967643871671606230287092183399893176181276797653261036588598397818694414504949011552622029207075089620846768902557572864128404522963735594950322515977323753774034254237615037553145442056617588609082131971984724619970446366091442954067555345915429481754376976568319309490803242224280134369960766771825240566207685761146155299448442552602435967714451402581496310117347738244581977879331030191321022158969263725559702872099327805819335924596001952764833108414413149353685215303428800220495630403392961944866191217473534219586704)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [11419359166850369186361264269701284026362284106,11419359166852073007804386768682279703336110169,11419359166850369186361264268710476715177986138,93547390294838224374671476898721588771005790079344,766340221295314734077308738754323122799133351436274175]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 33182148395494396267002408395993332478824126820165848010913374487008366669431466860559717086141262305475189824180291699124509205353637536775888241712779991904219126113464263768545759511245723131176405564166924640422414648549449852087838051660051936183733897434988349783078246899907180465254386687111913605308243469521004996238074072283206603766019408304257598583177261233599132033203465132793761346178732861014584647023828238969132968665301332311433094519572911103983827770697755621035005298701586337269624751841830327451935606716116146093173045020365251864609551786376791480211366252636346059946866709990896006573955248653672729187136747321281312840104566468301272953385821852634724076971884178861738310830357622156577296657337280739184032252655960574831787955914858891880870779085921820497612766789459214523321611008246474128712273626187053509392813825456559876770985148602046651869360083247729212288008010592566109130304632110085941421474962763218753230442661115816508927799722186513733523773928304556082300910388676258580936450257593004924121190420982316181093286891701880753641898981404448380819667260187081314797564641145246001211381963493825314067492507146626966373100779343896162230697621505374131890593174754812663670412090231312141922699674278676075177125404961831322709448676646510602765687351705899328279400603091941118348490096895200579793915562198307132150633806211863103865950902219773224515559025722179724432080936796193957448839037713698023979762720814024263354029629455518910828951139385705411592205492353325780076013985440935174124733951414547179599262429104166965668500538416721477472690368821529131159888470784002952677695683168148278414422233491087092933620067073127415118888301623352602970636160373407527116522275482873636520980987516912852376648174884072929209871281307503397720751510926806213783534462946114066227020163282607894819222987128703437102363122564488205259463609659795496817854335798963183524281735016888571549666385992678199377421307445910040543835648009922688043146370195227843333283156128143985139303421725332055043935651818014253840668225029918612418873184452827429479265746530014345889777573286776410536144011110635751542824377312139816849693957621823807450949008050542693324092118805471680066891785928525231716140088528908971047582131955813472683083151492549574347781506464100404301887608423681461771624811264549910602282466500222963481802558125627141096853410686245917318128256532440771046488906778443440728697927971254067325463169236276603329195364038045893490418874212123503628819815719327494223386373149229653939943208089895928082493120371804657631634827347276485920873430878335014190270085515662342621255334527166136174812524896935047716253884071049139757846580729643196889501216851546910329456625361167022527823273553963259984409270478398595154880043140)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1393964742047164207319490267176567569304238]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 175 s29 18944 (Replay.Compact.unpack 175 18944 30722806509510720241692261825366591599688969717326686619441335229269179947708723598512040012291389779384836955236230559421135658168484266666940851997257224789326984724666636305681374990811769086421312089667149720163579457625300996479691062209389519115216011749273205447922301598636913220535489371134355936760774839719935018169957900956740294625924919691563645868048519944488099868376523023936228231711210012578139776461042441363013331999745432318743730773402916999878296924554595070863048927602994592736115244443413800859301486365859552786652932144506589830416207716352630830567280278730947065113704337060741194608899872108081168737517153678414966370350025715997050385849983888973510613662395447349267531172105840410642774327135923284329270898852327459355625819044605696675202852408905882505236140258976053105915302586689290751691995310258736804230476133226830984670257854275773388277064191556571974549132032875022196241660938084811101289125999958066)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 130294369945017174007076987603509002980501093428953943020987010022321854349312 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))) 19118
  rw [show get s30 19118 = 130294369945017174007076987603509002980501093428953943020987010022321854349312 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (130294369945017174007076987603509002980501093428953943020987010022321854349312 : Nat).testBit i → i=29 ∨ i=41 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=244 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (130294369945017174007076987603509002980501093428953943020987010022321854349312 : Nat) < 2^k := lt_of_lt_of_le (show (130294369945017174007076987603509002980501093428953943020987010022321854349312 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (130294369945017174007076987603509002980501093428953943020987010022321854349312 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=244 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
