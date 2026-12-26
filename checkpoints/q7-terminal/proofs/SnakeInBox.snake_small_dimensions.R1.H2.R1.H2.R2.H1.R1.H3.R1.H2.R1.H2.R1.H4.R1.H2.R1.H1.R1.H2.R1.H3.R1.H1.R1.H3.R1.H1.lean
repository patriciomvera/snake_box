import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 81000834017446539126980612)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053)))))) (.fork (.fork (.fork (.fork (leaf 88520417992841) (leaf 114908697043081)) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 46731190509587) (leaf 15944596496389))) (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 30238247673875)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118207768879251) (.fork (leaf 118208171548823) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 6715326495144419672198) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (.fork (leaf 7896026205551422750854) (leaf 1253401)))) (.fork (.fork (leaf 31337759301653) (leaf 48929945346069)) (.fork (leaf 31338296188951) (.fork (leaf 48930482233367) (leaf 48932092846103)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31337759285257) (leaf 48932092846101)) (.fork (leaf 48930482233353) (leaf 48932092911641))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 88520954912905)) (.fork (leaf 119307280490633) (leaf 119307817394313))) (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (.fork (leaf 50031738724379) (leaf 50031738740763))))) (.fork (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52229017165851))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86440483642843358226989070) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 105014031999119))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (.fork (leaf 18144022437905) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 87046201075363972919787536)))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 7084274890716363292816)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (.fork (leaf 55528357404677) (leaf 88253503491431971867082756)))))) (.fork (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540137507) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (leaf 127005338427555))) (.fork (.fork (leaf 8486322024707295297670) (leaf 92919941079177)) (.fork (leaf 128104984289447) (.fork (leaf 101716168335497) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128104984289445) (leaf 128105521160357)) (.fork (leaf 128104447385737) (leaf 128105521225897))) (.fork (.fork (leaf 128104984289417) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (.fork (leaf 58826892337187) (leaf 58827831877675))))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129204227498147)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915728511147) (.fork (leaf 130303739125925) (leaf 103915460059277)))))) (.fork (.fork (.fork (.fork (leaf 103915728511141) (leaf 130304812916909)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (leaf 1433647) (leaf 61026184060971)) (.fork (leaf 61026184060967) (.fork (leaf 25841409253391) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049810447) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 97318524510351) (leaf 131403519221931)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015240155303) (leaf 131403519221927)) (.fork (leaf 131404458762415) (leaf 105015105904807))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365777)))))) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 62125695688721)) (.fork (leaf 62125695672337) (leaf 91882494649641645491159056))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 132503030800529)))) (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 103916265447603))))) (.fork (.fork (.fork (leaf 103915996995733) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 31339772796967)) (.fork (leaf 31339772796951) (leaf 34638441930791))) (.fork (.fork (leaf 34638441930775) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 66524279136309) (leaf 66524279136281)))) (.fork (.fork (leaf 94300641436780481642561560) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150449853405433495704) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 105016045559963))))) (.fork (.fork (.fork (leaf 138001528627387) (leaf 103916399583387)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 68723570745373))) (.fork (.fork (leaf 103916399665325) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519)))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 105015911243935) (leaf 140200551866543)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))) (.fork (.fork (leaf 9371810785588483047582) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 44535120453641)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925))))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885)))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))))) (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 48933972369477))) (.fork (.fork (leaf 48933972369429) (leaf 46734814781461)) (.fork (leaf 48933972254741) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 119311307530437)))) (.fork (.fork (leaf 119311307530389) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 121510599237829) (leaf 119311307415701)))))) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855))))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909905995))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733439179))))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 123709890928845) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)))) (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 53332690034719)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 52232909938719))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))))) (.fork (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490653) (.fork (leaf 123710025179345) (leaf 141302345490649))))) (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345490593)) (.fork (leaf 141302345474265) (.fork (leaf 141302345474257) (leaf 141302345474209)))) (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 141302345375905) (.fork (leaf 8302034753247350751392) (leaf 1859683)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (.fork (leaf 55531981545509) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 125909316706469) (.fork (leaf 130307766132933) (leaf 128108474179749))))) (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808365639)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (.fork (leaf 61030211084363) (leaf 59930564976683)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 62129856929895))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 141303419363561)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153))) (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735)))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (leaf 70926621024313))) (.fork (.fork (leaf 70926620893241) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 141304358985967) (leaf 141304358985919)) (.fork (leaf 141304358953199) (.fork (leaf 141304358953183) (leaf 141304358953151))))) (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70926889590897)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))))) (.fork (.fork (.fork (leaf 9482770506746634698944) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3211529) (leaf 3326217)) (.fork (leaf 3326221) (.fork (leaf 3326223) (leaf 3440913)))) (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3391763) (.fork (leaf 3490067) (leaf 3277077)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3293463))) (.fork (.fork (leaf 3326231) (leaf 3408153)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3522847)))))) (.fork (.fork (.fork (.fork (leaf 3326241) (leaf 3359011)) (.fork (leaf 3522851) (leaf 3309861))) (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3326247) (.fork (leaf 3162411) (leaf 3195179))))) (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3440941)))) (.fork (.fork (leaf 3457325) (leaf 3457327)) (.fork (leaf 3326257) (.fork (leaf 3359031) (leaf 3408183)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3506487)) (.fork (leaf 3522871) (leaf 3178809))) (.fork (.fork (leaf 3309881) (leaf 3326265)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))))) (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3490125))))) (.fork (.fork (.fork (leaf 3178833) (leaf 3260753)) (.fork (leaf 3195219) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3424599) (.fork (leaf 3178841) (leaf 3359067)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3408225)) (.fork (leaf 3440993) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3457383))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3359083) (.fork (leaf 3457387) (leaf 3211631)))))) (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3359091) (leaf 3424627))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (leaf 67)) (.fork (leaf 195) (leaf 10604306462))) (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12885426183) (leaf 12886007872)))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 10604339230)) (.fork (leaf 11275427880) (leaf 11678081070))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 14228217940) (.fork (leaf 16912572540) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 105563317338136) (.fork (leaf 100066161770526) (leaf 102265185058846)))) (.fork (.fork (leaf 105563719991326) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 105564391079976) (leaf 13892911144)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 105564659515436) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 102266795671606) (.fork (leaf 105565330604086) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (leaf 105565599039546)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 12885549120)))))) (.fork (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [9, 3, 27] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.upC 11 0 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [16, 26, 50] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [27, 24, 18] (by decide))⟩,⟨(m.upC 26 0 [27, 24, 10] (by decide)),(m.upC 26 0 [27, 30, 18] (by decide))⟩⟩,⟨⟨(m.upC 26 0 [27, 30, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 58, 46] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 1 (by decide)),⟨(m.bitC 8 4 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 4 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 15 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 16 5 (by decide)),(m.bitC 17 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 20 0 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 23 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 27 4 (by decide)),(m.bitC 27 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 3 (by decide))⟩,⟨(m.bitC 40 1 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,9395867650,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,46182978195472,81367350284305,151736094461970,81369497767955,151738241945620,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,433245435105306,362878838411291,433247582588956,59379265671200,59379802542113,332092513292322,340888606314531,464033908625444,464034445496357,464035519238182,94567933251624,94568470122537,367281180872746,376077273894955,376077810765868,499223113076781,499224186818606,57720213552,62015180849,62015639602,57718050867,62013018164,178140481753142,178140479787063,230921334984760,230917037920313,459649822396474,477242008440891,512426380529724,442056560644157,477244156055614,459649820430399,512430675628096,477242006474817,512426378563650,28725121091,28725579844,398961164933269543421546566,58794086471,63089053768,55033827401,63089512522,63086891083,34536232497912903700557,178141555494990,178141553659983,169343313154128,239718501879889,459650896138322,521224621297747,459650894303316,486039175204949,521223547293782,450852653797463,521227842523224,486039173369945,521223545458778,21745864796,25503961182,29798928480,21206896738,408630210234900743977504867,32174977212080062009444,208931102888037,195736424386662,208930563919975,477245766996072,490440443531369,477245765029994,490439906529387,472846644777068,490439904563309,543216462696558,208932176760943,204533591281776,208931639627889,208931637792882,200133397287027,490441517404276,486042933760117,552014168559734,486042931925111,490440980271224,481642737930361,34536448719079703908474,244119770468475,230925091967100,244119233466493,244119231500414,512434434576511,525629111111808,512434432610433,525628574109826,543222907768963,525628572143748,543220758188165,244120844341382,239722258862215,244120305373320,525630184984713,521231601340554,552018464051339,521231599505548,525629647851661,552019000922254,525629646016655,516831405510800,552017925083281,31947657362,33021399187,31410196628,31409672341,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26577834142,26576785567,22281818272,3664450022650534889795930886305,67385397410,66311000227,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,274910391472301,266113224183982,266113223659695,274909317206192,274909316681905,257312835670194,279308438048947,266113761120436,266113760596149,266113759547574,279307900653751,279307900129464,279307899080889,261711418069178,261707123101883,560817778692284,547623101763773,547623101239486,560817241297087,560817240772800,279309511921857,274910928015554,274910927491267,274910926442692,279308974526661,279308974002374,279308972953799,270508584964296,270504289997001,560818315169994,560818314645707,560818313597132,552017925607629,552013630640334,379611858025047785011482832,3723878398533908715133967536338,2416744297419774144179768430803,295012731564574974149791957,2525699939344351588941450088663,295005647204103767823323354,311907879299243541086212316,23909610725211147210973,2416152799,4026765537,6174249186,10469216483,36780085477,38390698215,40538181865,44833149163,3490025709,4026896623,7248122097,11543089395,37853958389,38390829303,41612054777,45907022075,129757137703164,120959970414845,120959969890558,129756063437055,129756062912768,411265941475585,398071264547074,398071264022787,411265404080388,411265403556101,391704363136410020340699398,31289353326164871090439,33650536567599693697288,33650680691583862575369,394124871286943072905269514,33945864629959086248203,191337842970892,200133935993101,186939257491726,472847183614223,481643276636432,468448598135057,481643813507346,472846644646163,481642737668372,226526510551317,235322603573526,222127925072151,508035851194648,516831944216857,503637265715482,508035312226587,516831405248796,2525699939344351588937154498845,110874169631,26714110299565811962145,2476177510334501902959153615138,2476177510334501902959958921507,37635807919851809476903,19797969280835569446359799835005224,93181881081063554290827707446968378520659747344683,257527913381994995692802349,2079954478262363281442927644974,2079965361398734984301899256111,111947911472,102821105969,110876397874,20203726429766389912307142815322424,295012141304800008190693689,114094936378,4209126706414113260082641113403,28558900489821163078034899138744636,473913975381508598435877181,2476177510334555939557612818750,494455678061052546466844992,2297839181240535331792960917825,2367220645020199975997378335042,295012731600610359648588100,2060145022143449308805405741381,2476152119350389026202514690374,2476152119350389026210031046983,2139382855178826834701491671368,2476177510334592010144664064329,2436553755900015486631912182090,116241895755,301056917940763964056211792,2416744296976998214624686018898,2060145021258005580073207730515,5709682305685905030576451060872606052309700948,291385511383846930658562390,36750364204313750999384,295010370147117758516138330,278084965896596592349352284,2228553225847193157073919119710,33650536567599694778719,31288614639056880046433,3268312835528038054057002471779,291386101679666085457367397,102823137639,84567363945,102284104043,116242747756,2416750342639168027681126224237,102286266734,113023684975,102284235120,110874038641,101210362226,112486945139,2466271570988042016593917645172,1709784646780773366659653855012440492937590,113021522295,2466273990020326973536880857465,83086161844304760700203810415336296828,478750269027835068952154493,484784271504135513069195647,3723878398533872666537954611584,102285480322,3819501137640591748,3070237586602510439716137668997,3773396000105323967912179667334,696981374021673534230876287826365559607687,2198811231504886504404969623945,162185370026511246986551563982979010954,113022505355,102285087116,2991065041759606170366186557837,3783299521305122794240196153742,2466236504464184582819367489938,470287788290532664729211284,3367337156862788469287586763158,1938474340153056681989179226570437772317079,3644777174263631533926868586904,470277161668759962972721561,67797605706495997883648211980384342429,301058836672367999631790494,664302963572076130396118206641637491347874,3070244840157428127491185906083,102283776420,680645826161727554313344698854611398824358,696981374102704108421036125896660724355496,85080896402656397139494066357909393836,3723877189608053071708579172782,102823268783,461828407236833154376339889,3763492480381354750471275680180,10304702164991478401066422056653237,111948763574,301056475002715806500065720,696981374102832885625458049498727904448953,10304702166201142054406405964435900,102286004670,3773395998924588214412358717887,37192671763905632932289,111950074306,3793203041324257920268678074820,3783299521305122734857978089925,2139382855178826834700954407366,3525801946881099906468214346183,3525797111177821447951515521480,4169529558678970041954773569994,114095002059,102820975053,284125610047548079492993487,3723878399419406515654096589264,2357267556681259363553881133521,1881880445346907620353327534546,101211345363,1733320387077744279796490441173,34536232493505190302167,297430878405763610013012440,302259054439693164347757018,1733320387077744297390018793947,302266581756288516842918364,555392668548685884668290331002590109766110,101212262879,3070237586602492414317411733986,29856974740725743986936139547644387,30830530399284500837764638853992932,3109780340941191454815375233509,25151356598886822673028006196384230,308312391481982579375968743,2466273990020326947152628322792,70456386216624323759461067773664432620,23041728506159402222755218484400621,111946928622,115170382319,3367340786149004507199608328688,24339961177118580614623374885818865,30992789678531565930422283925426674,30992789678531565876414272769593843,30992789678531565930457468298039796,30830530399284500837729454481379829,30830520495764186554687255288386038,285332469561573088397005303,479948568225676996370371065,479958604479581744309408251,400169500385016218778800636,70457359891139638563532955323616924159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2380238164368386846990262646538391792862775353470689400907770613011426449353130181062844962078813570364880988430057157980806521285246287049717736717104288572577282438524522363644461666096534418782479705601362975841128859670528301458507900286590900936501317763308467557927553837057526131054438047704255756332482927587388088767622088134729667768861205450741921683596998002875112267076163634244193135733803748007235239110974844496170753701197775617109657441752383095660794281700085272802579323555544876525836841032221587024473879066486616418106854846172286474909729166715162013447166054818840123898508260212887572620243743216979206543644478621765236432749483523225560051649044859174710172538800875989248998128117711350269803743615560094489056602658910494917928808352221804681529360692194611033269806313485015886554625105013120515581103621828656058109240097287528557302958818459902304960650062561282752437425973237921497366530840214195790688126669684871815679175927391638767432022421684500630357697993312093448189851663769532948666233322308120890765013929947185750583352981472928740065438790527740004861176492486199946828538729037377931863345111832927453904620286489395588476261437083784919999754254520844239059809110313170945447815618757135106410298899919209364999059302483065517495384402021071240988726093128736762043867848326785582363275911359815267740122952127743788063847114242738261787435034956167011174557513418715259858888644505385247290824567793151934348669816347424342437498874650796355061889617525921524898496089056154446717156303056637435832020867523878882217123631441886457820787207705401257971131024501565783200832123605794134829264247060099126950513088069268261680196398459189647697423470861926366728601147222136715262027567013180432032420943959390867326088591930534106294371238024555738061035955193418940149722860728016762955843047838420713797372868435434908888778880301388457493108098246044101230275334316022419853917478863371518072163607782118879999495227608831204853166471405370201930861748631785994325749107929724448043003334486546684679425578055389465785554031777040742542316666837927298891728944729490080125922165263426088215374376370912968650715192427911650151272768661965062213779593713851946218752708620562770341756270715919975853387515691379486203028784765407477087290352128415691522759380801915745689567622181065050687145219366241051562721016537751956817266620273966132011769327831783702336615576859875915093065910712939445773613050328565918416263810857667055430994297091358339645984006496345054639535682866696651732485970438609501934266773708142334753063780906597243490123142720263073396543131404466544067272338620070618789902787106499656433213558385390275599885255867030260663270500191101307735143558429388751464171710856033534520025473903135258013026141704750428708205746463187154395103427182915906978410326157958389830730967844834593665718316433897557450867872692615313387612448643611462669738646264569098156680849611242760041815144094247008447049133781436340098898088760924679095695765722124686413220037315603396436731412422002488746230923356667632836577529741624538967433131790122136962527501911750029749480276691951067654212735321869234816833808372351504681070434862999082757417147384951621109408488137041800766550607359819685907580604235080319631833727842455202447097107187716239621934333173877020544182821555259746627184966296178654630561513420999674407908754073424932769518940393168415504742607222803783987544683087177147743412272175104365757239499672236054924165060357174636830134883717663358854702664574804941125078444320318677662307144256470611861238301496871447770687245686564986933612538348979182195747204923731659831483087988273870712308530445985802954263118343394851827837983992076503467955126388760630508360794281506989517946883729538220091584237760316866064435288794740310808355215478972619783509409891916447179619435642124118366670017666427402679146099127721735718236837367330944133109403353060838995024385768965453166424650315868381773311437102789948071514686065268543672159570291294007580833101510370712510470043218678795992873157727028705590828664495594235493922527369740977452918937201715595223220660749821731989710282756022687275560117539544074944228607707771647466197549435863060292479874929765370838207327818365541879271078267861824474205892507991650685358817978676191289151395496046859531149376877477911478860362664127898898967115331599407834464258)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [268405146651481279625531904,115168023041,23041411575373539355751948296425987,696982703006230821012279327862065770959364,3733781919438559667073520112134,25475914766627096899847914417197575,301058836672297609680687625,114097164810,115168154123,253228318989209752806616308309103350290,2545513032866859723422497837588,2416686261896018090199500362262,3723877189608053071699988222487,27585315141253940271372237661835801,101209379354,2416735828444972180940004823579,276870283918123871910335004,295012141268698634814329374,3723878398533908688737902826016,116242879009,28558900489821458297999871284515363,3763492480676610742045980365348,3080101211478870072072065389093,84566512167,3783299521305122734856098255401,28558900509164714133691705498047019,3783299521305122776637540635182,3783299521305122741453168022063,102283121201,102283252274,3773352469772257303686535320115,3773352469772257303688145932852,680641837828544599656069614922436250604086,25475914764209097614608468057952824,2297854898456908054477278450233,23041728506161468258095874416710202,30506011840789780536692826153062971,249905248999747463862172501622948336189,30506011840789780536677421714018879,85080734083956028483959120700346536513,3367345621852282965716307153474,301058540497565136473854535,301058541308290038167605833,3763492480381408725488492253770,2466271570988042082564615311947,31289353326164871647820,32027223089113253712461,3109780340941191465814249509454,22717170333585490824875045145940559,3763492480381300654490599133776,111947453009,162184964378319173067663356096038965842,3763492480381408776077034000979,374776154674522877107835477,67798417171261757632956485501488140889,295005647204103736680682078,3723878398533818651929728488034,114094019171,113020539492,4169536812676555550893413208677,302259497341767517918794342,241814238730091270764696167,109799772776,461828554846790343225610857,2416716485041508486718147039850,4169536812676645655884194386540,19148902413385763214680613261283949,4169524714710469279939036385902,116241764975,295005647150034184015811184,23041728506159402222755220095013489,3819512132756869746,1328621887211119427156409920999575716369014,25475944477188039748974511996179063,3773395996563080669823899800184,696981373615926283982748220930853237166713,111949288058,2416735834053304849681847063165,374784861591768861665694335,454574557099129818909020802,3624823851101936661010415194755,18824344290380910050531342291866246,297428516934256594264887944,2416744297419774097997057659530,374784271350003903954096780,287123632921345234632269049637967237775,3733733552221550857218802979472,30830530401702795198825277953577617,489630011036498777707057811,3466348180898822679940456747669,3723878399124258614864468775576,3783299521305122770042350178969,70456386216624325530816945786311742109,232141207274246138462376606,454574999821002989960434337,29856974723800339718409370964759202,37192743583977506771620,37192743713720954688167,696981374102783361978372380764608531010217,5709682307680071592390374242083761383137514154,116241961643,114096771763,232140618113349487755760308,232140471224095774313026229,23909826915584906826427,28337117550869238256317,302267467254038449236808383,4576057476125528769,295011108088938300936131266,29856974733472189105270564448539339,127895220419994674564521869248765150071068923040460,2545476756236518946122540257998,20284846164662158320711406885868241,166173459780912400963321895001596203780,11151712112846720112133233631765259159920546570,422945295861616834422834849548376347193218578586025193977206969151,288967363785980987213878081,2416716485631858346868913836869,3773371812585659403318149387078,1137989315717702197197987425071765377782599,23041728536384761322409794609124168,3793203041324257920268679123785,16772098722737419833344466591986353492928369482,4540129834176254796,23909772878986988360537,32321614270791040504667,696981373615698460698393135481845781009261,33650680676175667401586,84416120145519755119347424106388558707,2297877871589778082503177016278,232139437269527187454071775,3763492480381300700669818606560,3464771155511046866831007808624023245858051348010265802110267873465315,8578361954808469651582858521486469619132453047057972223814060118553657613569122008457336264233972,1018640344498021515942214835365227792164194128594254913726696575908288091638960130251486630911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2728187531911271294129046966141008784952907417484438982039890222832544633452065684928840997795094873835720561892673464175456961558096134933014540392839999566543919410714004866403060641298057559954451271995473972999162287574725746414387661494435493988682238467577573947038215091431640430436273255068804567305950597211191240493136021431478043749460411200371306229674962593336613909536050362860968598833896832438230785219342202830033093451046545916785326472111649565607981992104640997701382576477901100018052213585354563104811052309082456128646320030557821173935729558446837272004343952752275852147200893812577877022680358881055461769301099364401285141979481439800833516153358516143342329036976900522888548741311732964280403721632539281768421009533681615463442640292247628131818584277341504580611408109245087354400466100437609310069439368769195525252234189137488335221921867785271169720221677236367558858981066362905474885325631043028659370350806762826885799322723476036781764062507029668764007548721727199238145035810536992730483629681485236400687038322095288675501482732475103852887163773238773654517135503376892337610899110721440693621201044506938783478810915004144953969270271450502085493892233740321010989794717120822856742287201538009267922856321438359231549540206144304075391819472882788786873031040270631804758172224418405003079945426231987515284864706025190197580023497497077934123224639717584597007522129149887734585142978760625648064635219162187392569258306690236295471841552013047336627858713577355868689288391259590912115968118291562925866013543246817894988592123971754804439047279967541649949967885526425635008577588214037209622983456161478517243074475008915010888134184734893078338958582994323610775990321931346000535021057299040048258451402288744550849923044635127780031221320552124592850885690672610370014565087769055921112679002156755540918088735508442114997234987185384905572669765096271434654812038287858180708521448445753291265623484152679951595810460546792089990511528250618619112120181066929734164945193537748149824607320487687152470419543240716498095167787326264361277176307887186439877829224701328413312609018443012725553445018539262561201701064435912047951228843423997441353039408593757394922046206740779767120639642586349493443406315467784028370335988239270015342168423379463002338576191686001297818091935742326399201490507263209911883652800145415548517481895967115111644567077866559181193729147125844053455621142700000321200034955936330734030491458097254919909874538721933617707304828074419920184896076882949333920431510108136158674167520070419257201794795706674433663315328780538768948944864191990014888865246403449667164051116077496078515940080281545919071709717335160340403205597573083903317659064724682100941294666808678889781840977344780196447706201754694021133122956118396463522350734404847229628360773028618731455650119023767113551512769115168874830875330908149316706952082386638940310215426535052549515883435115373144049653169685019004554096230595309542912362895704745894673432299209398664860324928050740977451756543232352739471637544337446130572261811496526570095681708146570381435249522189234389987675443370048088012542478057326478357085526984403452833730403345614353841313351641582616739334728528927591435013383776727746940760270905530519156371215302372327637816336481221213532159959224330596199179598032945489621028690)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24339961177118137838722410328134696,696982703574187872805471228394173193688108,307094610216265481500693551,224887063195659512342090800,285338963446067922303620214,37191554706249824998520,34240472037204135482490,3773395996563116707419159270523,3763492480676610709047746139260,301058836672403184003355773,470287197922664710911759499,3763492480381246595901639005325,459410703171527897864082674,6302376028351815594100377487694137807758475843817163363573,10304702164986902995967419068749047,680637185043761743939122031412482794525944,304684728561435151883965689,30507259758095331026126583596061946,3773396000105323967916474635515,696981374021673534231614373698323306943740,2416724951802412891149093475583,374785156793719442012574977,3783299521305122770040470344962,2466254643221995685269370574083,28558900523671824005096054224491780,2515763782460643948986347033862,2515784337298990773607721866503,2515784337298990690040006317320,2515784337298918632445968389385,2515783127635229254868411618570,2377133843235266664079709705483,763345969816072636750460579405562890805908394743960844,301058983453634264909747469,308312538371322039957984526,278084522940520851268703503,2377115705658155273135950140688,2218658173032152683010557220113,2387030109256474025168583267602,2466258271770738362762127217939,2515764992124405432545580160276,2218641246004390540363750708501,2278072040624667082946726860054,2387030107042468368978693592345,1687964714027935174759746394394301533066525,2466254643222374073399976662303,3763492480381408751883483223329,30108185147923100734754,32173968282603196323107,32174472685761461818660,34535655966782998517029,33945288098829181195558,34535439789602838222119,27451890065298370401576,34535655962384952005929,31584104822205959607594,31584104809011551474987,29517529023204852634924,29517817253581004346669,30107896891158669956398,31584104822205691008303,26861305980577678693680,295009336624982708357535025,2416744296976998188239629358386,406215605132538870822868275,360275537912893099765470516,340930363831959589640279349,360275538129070279925765430,442483380261475680100226359,336094069753274360757032248,319167042423477278177629497,319167042423459685991585082,355439244338615427194230075,423142632894712303955416380,423138205676134613663028541,165508926912646266161367912363954541886,308303831273901293110203711,272040779628476411782600000,253902021312832249476519233,406213243949297436000261442,324003336069786156507731267,162185370026511245363111953920644093261,1257898213499540007081870234958,1257898213499503969488221246799,3763491271455481050856539723088,3723878398533872686328894494033,3723878398533908730530352502098,3109856503562975099229216085331,20284846164662158320718004760450388,35049271596843900279592537636476245,236630168396478300677392952305434891606,67796956609947007405797159546214552919,10385831787687244639828752843969886,493256788495342665231177055,493257378863210619048629600,4090253029095270880087980479842,4090272371908672979719595070820,4090296556919147956344774661478,4090301392622498481251604567400,4090301394983969988251246466410,4090301396164705704361229620588,4209126711137056274081923863918,4209138803052015969734732486000,4209143638755366494641562391922,4248692427096181505826641581428,4248709354123799555275068380534,4248735956100614165207198209400,4248740792394188442878695839098,4129867110352403048884752455036,113023030653,4169524719433412293938318611839,4288342778194333823703454946689,104431195522,105504937347,475112864947218479671547269,475123491568991181428036999,475121130313705348586345865,106578023818,106578548107,107653666188,107654649229,484794307758040261008233871,484794898125908214825686417,108725507474,489619974782594029768021396,109799380373,109799576982,109799249303,109798790552,109798921625,109798987162,109800101275,109800363420,282920816586847326348252573,282920816586847324200768926,282920816586847320442672543,282920816586847328495736224,282920816586847322590156193,282920816586847323127027106,282920816586847330643219875,2317687329479453339226283120036,2317687330660261172313596106149,34536232493511633540518,30255578934535570724263,34682797512225863112104,4863953572553266603,28337333750042583897518,28337045488880106608049,28337333719256258319796,295010370147117766032332213,20284796639806441709977091107198393,423138205676125801732085178,1267804147680352996499180033468,3723869934872273547237672064446,295011403236843491831715263,19797969280834683930489893802907073,2416677798529620899475105158595,295012731564541987458782660,287752387290192793398777285,19797969280834683930549271726265798,2228503657674979650838276085191,2198793095403964970727503336907,2228560484715782065343349691852,24795342688717003560398,170825595388028443832807280296320996819,20852704107499319129676703869441492,2416750342639167961710428558805,18824175905145320743450195210147286,167500983806671164854429396569808573913,295012731618624756815861210,2416750342639167902335458448859,3733767407458171298334319973852,3723878398533530386369204688350,3070237586602510439716138194399,232140618563834795087664609,295013469434291734452540899,32764840560311006369253,2416744297419774115597834655206,93181881081058901749324779888037541112377570760169,763345969816034523130955364769770862960083554139117038,419653884914347721459062506277114148467992034357859593913486022128,15178909146914496661692789968919720198660834193917273312096458811532077408815755171327]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 29067171072927660102638308675292058794547327250141715165035272328496954016968743254273214981656711563512214564573213459627759847858074825253057663807447958420674434332497686028139103352264200075694487257367167786898675612319820999973695326116388643686531897553092363510374705648689099216809887859936626035202546977142145446658114538825564365123010797125958306207727005404563799055681322685904998127625066662159310742399012984957934167097365824946981792658372507601379524114104673265291173657361574094277075420434715131776888641911834990749245846999980611061128198198289446793895310611269074039075102371327431073087704380583634969698303610019420356119774356889534171525828862326954987752789018889368293088214393096332453758998379997461603222776122884483831008632371354156092726452175001747764418606107730644392255736750907516415506281482381914703255678428556997042807982930799703592902552731705241866931842235241504643294626131662885714218405954699929773484345175687659527488910179815443837500283354286894101592299768920175322763825794756972491586147358567144722289682618359960252091905632689598649580470608822637820833741693654104705749638195982699953060447119418639664478983428872529162935013819595028333030232506740722863745286828499250194531634612387893097598441286020764168894782375601259306562483602847663397251691227707618829357959536066146036386138881650593715396081869803777985339931284007187931860316978911540996582295183440152038905560875164914261831571488105310231951190745413722341865241423668722493566165276874740443769012225361454068763232248873619914264938746874742336163407220989926279746969284031632359373470131010906571427632625963489601204456503913953693596679681451179060172677500035957933681654807489576424260108638182849756631080615303828052670384324666042299204844199020927607617343991315541856487621787604814785495634206983896889804243640811688542509776052323929696633427593991243479124643756572589876035805267546888943770907710095778240888304680874315304239503428829184847633658356528761267896045171856967532362379835059458067977748211397042670572550496177393974128160968539801222025174967337343888613549002210898198162508114874060469006016463582584719658778842909449817588364934570774464034641823420758819190552920181225217064487350212886596934885371708725880535832998390025608865423654953620196542543561871337287204219519166509652311182231143652489439277881130743139171486492005110221226983978558993725690227990440543018364857015851366697638511684866208686428580624758646547957647869148008945599465890308935443736003145191112865425361551504666593338415938835835041779989092918942066415971660730523752832423875941577495217163968177611625341891276115905106426538793703639156955828133610643399219689318360436410049991131506718277834600960956630492629865271339809735139541209405160963225097035269314851856625749073766902868040741600386408236608761450148354971040338631028296275930914881290987478136982250683094932309618939535454863634380989827569941429801542477957254378638666162015279539500418105915919273998822930863011399095592411820621896832991090864879722263951718444534021430129714877508636108259341889261881715752537429473028018482563407694916757184537152244279938617831207355604765702433883563029620051337870385691674519161740300276129588496281475225434202799794002747048944214959568820070213865912867105217768485824389987571063434839918714529114061518574182143105574688886574533998317651437999841166993075146166002830643622974359583051886231192091352070210148868557736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2297829509686404462172570916362,730414683325409519968695449843287760424798329970136591,2476148492572930182314990343696,2436534410725430145565474788889,3819512132756706853,18986603558747199810627761856321062,2416735833167861145145346496039,2525695107773648276458404779560,1388516236492877648876441014385623210923563,51227280885304987289743623409103221665415074134277658477860400,763345239154424281661693725914052544601882204856915509,3437804626022099816419166600160376306108530234979004696353646516901439,15603949493767611397788125270874859309297022393985465111714045507161945441169739617865,2416739461273719756116578145866,4576066273292424780,3733781919733761615448401385037,162184964378319168934655794120283395665,18662045397050226498220725339428474,1312287004127529658985087727291440072627836,34240472021809630516862,37488252071820866033281,2317670402747001198388252251778,4288375420962657120933182346924,20447046011897116604632826269275832,3437804624013157520925589697371831760424230239371861253258605546084030,34240327906621554661065,30831778316589461103425851427264326,249912064592538741428264112508698924874,76536604053395163397802061585827961029848685554066888426559309,8430378666418597221031102211040540652074735446,3763566225299181169420174006105,276877515438073544204883803,1904776277061391570686541554702590035017690890659908663395931418530128935605147647]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 24121833005052141659089715957424254142916992717521135376394654491726476405322214180278573451455599519943219180105569474644003439579174238990134103956099279933653549762437247910046679940833928555928805023271594375308507500981084254446868584423130962984256328602889193491677058172089017319496426716454744003792478517355303346213061976310197694888246275779778931145810469899618275413441851260136317833887009308681819055829718912582523833882518886087862366586060693929221476942328976232172754132468145629243177038912729741474922296754519435477259727186916002981307475489630746848182777468118779381035915928054768014241351950100883609603004900987000445874807213391538928722798666985557123470265481700300604777766802379373178215152085969816954956588019262094362695057259548186993475193268817735252671509825524090427628877473874623269350664444740467653669857799738785187583104353218220399389295087819073396687289667043899727568790440204629299362923930950101817107639858166651240892411042554537643571609220495077261555463641696961862822386456273250727378216391827758467070933328221253607442337222060641219086222108938485139101878661157772532404516805310835091486186591805625518603106811467664760491429778408590778073025518819512586484377135476684399515961935180030961520835203458994150605372417791930191451013566686043727546495794667241209703614721418768292431468108703731763469030886930002048573910740707844250580267187782657880992145995016475086657798291246983321648582414414658453428680624510391340960659052259153141041002317071815075195121282650018593986574584740669030360589184031124368299989842010742515489512665677040885152254569524506938337203281744154785735446748388097585423465542970625342354385508023664039544353846948565065114687238550416083790317155597644641864699270835851922016035646381957956201625498816787674434180995556024306174696593187266535308123324405674858301568158716096234934305124904119847515655932480302492310990623886268166051842615575112713938451723816110866979097631632430282099046800720613836548010592836709792411023558021364642615282211649656305211210337350577621268204767253890485110037813412460559663420617038843866127886715416483668675980606713124443061356963464978696018406927144762719175424356301984928606750451156172279098228170770095326021603309087294321775593510236098587987774018907248930490228234600212540348744826278198591916742044198430588220389343103703743362401349873413716318583939453138209813455205623601375469883057507485462462791225353619487225449956396513794714155737311035678045748331756341817071375424191537006863149444428017415163454419962446447482512376167796282842653149780696802039392762925579298316025922098049638692334878200618830908353473052404269712375690619478252933685300879194701353721196727964032651880662060471977571721241227942577658787294821289301537356837541713215809576580789227327729191857273950759307621662274367608904155116328439141433)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2228560484715800079741590738944,504140958497269177328211969,455783925712684010339964930,85080734133505068915752721102109677572,162185370066125326029605977209815701514,2525699944067294602927847086134,2387034944959824541282809681976,37192960029468036307052,19797810808792143628950065310079153,167502525477800362327216208234809530655,232141208373131048906037536,155537688445777277531608459808732092706,3464767863698365104612227070412279834513214290093698977731651130267972,302267467019816075650636102,26861594155954623846728,2416735833167915194939288754505,664272391165903886098524722651838063974731,3070244848421623515705372252493,3723878398533872701730917554510,2416739461273719753907621894481,696978715322273227600782983254887592302931,27156778182317086841173,268409573888093161519683927,92085487222342264795765564327662313262997802457432,287752387290192760381086043,1328616569487483327042937524943375200164190,769333011451848205597090205288911264136718812239108453,1049896470536797712518548265321,2476164203885642158507327035754,2525624985795799388758018595187,162184639830051325739460439622682810740,155536227854754387459920287258294360440,2129510768264001333967905724793,19797899951356633096873553030191483,222468326869541567297984893,1328619228267914212697565852538944950245758,93181613390446756910752338060114128743912811010441,634619095265242205891655935715300248233348239035636113,634619095265242205891655935715300247440705908525406617,1904776276840481757821073155730768784756919171793932843476106492145041448400492979,308313128739189992433129909,1290502946899312718516175554277818698471863,20852545624570838569360219066079672,2047266340294736996325936908951860673518011,2476109802223759500195002423740,169496610900009478621999877383841126845,1388516236492808304886409990536947348543936,308312391481982578569746881,1388492970459206327470186250015796738791876,157532098287502432439799499471415548357,28383418772753784009433714917821973539040994447226336466234935808993794515,28383418772753784181103152895098951569488426367127300789017436413459700189,1328619228024931396194344241227396399765982,3437794750985887153476395348512418819526375626329222915600964984642032,51227133729815199568491682863629279474901214328805308399360500,3289501878672990369224104419254845897063394433653063715620368716667389,11151712112845908726645210768121768111918553599]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 36042339163462130568412967511608331408844090244980946112011279119511781290569083894825270940809424458407531918203377430936974745032768188340181532349606324711534429962617256156195884645712954160127050594978736257635916073417931029147945360655533022843030519738327253654979940711493066925264848460135615707884387694408379567189993964248310079277582773395743039442821304315833682193193714355114533239611645151141175579795282516363650729163089635516488097006831515870904969185039301045289162572936628937097787071030753058213196738111209801339429093967827205667780101439568067018134688348574250384569832166438859551280485483536814329986518853217999862152079783403014800359590451855101760987600059092751771933903349815623880003064582032389375643776184674959579570400027633630438769433498323564708845893579642375973345015956359615956986102939429330133020728457028043100463980152264767209704818889406999232341979898948366716755565650797498183450114748417766482930090704294148084115795803382666160610483809068714714484359095488284721560376232716069398437337095918486571693290682294106169077582110281327964193626523227964456249933222388752198280799234962732118011190743036869737903367236828833737606879857771700469400517274681169652245915439780954183242062963708026637924355700779626091997424009533264900778796024116380591564203811847594029921449223347681408498311541910794009146864872685095423206936515964207996505673114649501608187233878400871488146957645327871623986733587927154739819479384320247494346174578250227532609736738867897728530974468219368917580121925483469644904519445053562474792683447753443268952395720924075118017904784616214681114484792146481552066751985441950552870160825356610470517050225751052964509054686054054193252124399716367685323199459663870310059797680888746004441022182882695853452029934259545072690107180161990184389034001165119289076865514884884832969871483492579167492841483377827757187259066471520861373532139648394622938183232350406781512775012242367802314056578271588380277752108811195016182094629872073948411043737066387758476320814847018865797479408584924602748149973265223496902121701029264252401709949082004717804504506676606385812069232097012613353828228752662830656751551677374767808930147315735732723667476927560235300287920906394296594083131623802360059195322814352674502602230961763780403549651246979511143509661096945543204244465637142171887673099405207753094667580606205292152130465986936406516679906933627160809801171249571853601133038178657278877363717666830958325559150897345483774493169592049789818558952040779592561165762688593363079714767364660662571432053561315764522571732894853843128752802539439675290377352172672898615801467682998408461319699879612767653442363772315323477697939929507777315554467184236510900442825126634056646897604240071227391487429786730781591796947303264100110873423882169924714088038384683934144324605256473235080549660824263243062860912964983917095922426727465546291353022573064492527289129925149962142029799992146268070)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723878398533314149815147076109,295012141268764605508917823,26714110365535969745720,2337456890013122228009368132410,3733781919438559667073521163067,264782796933714012697238333,308303831273901288814615359,20852704107498876407818934840204096,34978161647371867462465,2416739461273719729718365952834,2238410805652363463629657447235,51227329913192962053059308829735225838825119096012406660275019,295012731564508993519983436,19797979184356031357397783963900749,3109912123005168592740819737422,51629064436232523688856170630638000883358929903586012572851023,7601842432611695933899420826577002598989982170316887235413,2466254644403037751711425895255,282914765478284221047970648,3464767863899232360144600854849578584992267074816763311146929956494216,411048357058066173695499146,2198811229143595156785464646540,11107099725437737976175302757412215103877553040,226183371837101743480375702129334877230970074280662549970958185542772555127712,160190797717480926928280161294508759972,2278040604716254222065347828645,15603942084883703945815069653550803772062888791513738288643816060669114073017024945151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 81371031899307019743804556133558327436395689027901192604772855920782837843343413534717012172846674361013251415820043944002570074895098059073024292430732406442571607505898089109020056234139470795167708145992641619097513102729438495187327775401133513491066461116232620888290918271479909456323565169213808108432948647717801861356132605171951972324013593419206855410583166919503545618146584888553506890887584834431489672421903843699421497687926347665325211652323185660680990859424422755471170824107531567695007801412966800627162053465665715299737182566540948308195887940019941337298837680575447192806505138334228094626216606925584480159901481434642250839039845695296272200429905026756774517838927245356431991098070284176077775279816437899461979810302361987821395053603091811357466520316372600711845307905489449103987181476288617537146992369920608457907733886768691222296387621054655979507865350195650073764296165981337719787120979025333997194831793531373786592078587184373747755015464299503185951968131180590422096445327827623115492708017509280097042239795223202781520714208847346773853324553354767938398725342345600867869952816578763276716182519241840576557523439728503019213624923918814829341173370088867501819981481098570256978846104450128369492942403238348998608495104608166382737113999758045474427535310028533451397285509761505636074409352878339684895796559726480720212538956851641330082465635281270632196899855065248999356752440606889080676078058022056510611937632418245195719534771863371010622509483903844328577090882063784582018614967463200157099191107477917157421597798004962682766633029390583244568695088548737343011009801105408936326408294200628901631670023700529662769669350211762281930813555915091516237808713552895197781021687049625854025487644823592332195380928469368327596327859805852363941874223315351235862646494696056707056686953136691506394980899568094307591190203703927395321631767164734187248724989625625225526985346016176287808399617500117480770393537552031347301643714780520540797345057939240290468448568480373969855126638315813281053710141807013082635956482947458145306574525883704400352504487137884006587660937646255042128468427931091624519306241662665721039007492269280384445779566841974029785366686203788560334039675793935015031680635417408121452345993595394049823048013777299601592213518651389019221765508578029392593360396327153630668500247064527440120974802234322801268742665551310920467611933435605682746630863597654491198764197563301807358073217496938345647314781901167316071685002904530033757078950895256829936092582006266518415332864408071470603584878202068156405881883576416853720604278058714769350821848155525382679522314758560868561959063135449632406973275632959975290756926859490157636259634814509362336970349849389452185759452640558105431754444789684162041053139088054974772453020866051871495572714785399997082913284029683432963140584663079689136765307157235613329152)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1355849129268398187004860574906395698142286,308312391481967185406958752,19797929666752836502499743209004195,10081102089498557185378438078499934931316120741,218840368692951995351571623,2228558066273847025726294826152,2545509405499051036976123714730,297428516934256593191148716,6302376028351771194063787864910451679638724464966819028141,82961168328381060406225802022406666109332215435674762870922419,27585226001110549700297291700280501,3367337156862788462685952023734,285332469561559861776784567,2069153403604909313644324564816465576991928,14006153015856436930172827817199496164164574393,304684285551311819914484923,3763492480676610673863373528252,236611995357477056886497665548647242942,102285614271,25232525848965277569521101042523328,2387020430027524740010880539841,10304702164988673919436088834694339,2416745504574418062178744147140,2416730997464582686614689029317,3842681951956134581177951198406,3763492480381300674281539542219,3109856503120181183861853428940,28337567983399742741711,23041728506159402222755218484010192,34535493832798366833876,286549955535177423356173526,27585225980556892053241344731946199,32616654085183168978136,3109858921414632362678089489626,2307797108824925572868450819295,1328619227943653168704001684171605659360480,4107742508908420321,295011108088942715088805093,85080896432399607344587011642351164647,45677323562231731524274072920384882694458347560168,158193710270861040181265948287959047403,303476393019612087006141676,89162127026854294386366533410273445531619780730099,291386101481450518387629301,291386101679666081696849143,295012731672674566862413048,29856974723800044570495395249560825,2416724951802412882353000193274,19797969280834683930478898686631163,696981373615698460698393135481845244042492,297428516934256610371116285,286549217611371284277501183,15578742729772703643040896451091715,2387033729982698209565729758468,298640689741153570307316997,295012731618624760842427654,1328619227943772032708437833741321119997192,35126023839124121132299,297428959638095568348847374,2357267556533577324573147831567,167503093424890599386037849567758785809,11240887867063642683024573263847597223783636249,295012878904311796973837596,3109856503562993133419739553053,193451598171349688572157214,3783299521305176813237878627615,28042438110221288938785,3549179592655150371,227305653569584767202827557,272040040677724198036315430,1361289658887129440048280389664088835235114,17363723556928272343851301574024491,287750321236831137860656428,14929656121781454110424799922887983,10884048717309547152757962546126934284653567280,33208084954392925543730,3763492480381156550297638575411,67797605706495997293460516603259198773,37192905966481298562359,3783299521305176784648696470840,33101942368427631102561061720890681,206045917742718942024021449646495735098,19230042004891513066336222298774843,2297859734160186512993977933116,2436561009897618968197820128574,1361285005047542413680798311528592954105151,461828554846816746537983297,30992789678531565876414268742540610,29856974740725743986936139279146307,696981373615817302942164531988236096937285,304684728399169200084917576,2297896001934774965064701189449,2287990063768852693607158783306,34481304692310739782954165007097164,301058541308287839143501134,34093618750726335110481,10304702164990592849198520632843607,3892234614885201898028365323609,4143813095423581530,273244834714925284021345627,2466271570988150175552741973340,2218658173032098639815028776285,37634727000958949563743,3763488853161210035830299434337,257529537037775644066323811,2416735832577565334785567104356,1355849129268398212393925739957937076444520,20040902584573217726409714872491373,555407955725550533873889756378362844355951,3070244848864273304883368336752,10323273131373531958878941419881065943535282471914682129783,2278081712621519810338830163320,2466267943767591090154230521210,20203587747835531791125457663958395,20365421138231644363140675460996477,74445774203715787254945616538280205694,6302376028351771194063787864910457724267822538112692559231,23909772878988867476864,2387033729982806295956517428610,162184639830034395465161396604795723141,295012141268718426022911367,374785156793719442013101449,1383073708244919693518825412260563230989708,10142413177601617588666006243122576,20203587747838631258496190958804369,2822654423304230979103673425298,30506011840789780536712614946053523,30506011840789780536712617361972628,2832594202537151925979143675285,2377133843235320707275238153622,295010812923025336249752983,2337456890013122232409830595993,577178715886279451109385750502753301634459,83086161844304760256977487909752544672,19797493857452180447155474391047588,276871169560019785146932645,512603439234571581551156646,2387036148129485328603557600679,33507352820396630084758815147400616,696981374102783336583550101968689448754601,229723357652873638582656432,3070233959825051595825124318641,422248705957300,1901671769201714720458137410998,2476109802076023400422259137975,2387032521352242679496432885177,2416735833167915194939288624571,1355848464654430051048671358871071753248190,9991866436278837767995297776654282891297037760,262368634679266714182950337,301058097577487400984387011,116986019511631773278714811225905176005,297428369414349415783275975,23041778062448813709110373809429960,1546370692859968414305841819409177891184073,23041728506159402168703226862935499,342142536692963524563443149,1546370692859918862853756888927043240730062,483583610546485832255610319,2476149696628070683185024572881,23041728536384761556596974963695058,2476169039441184532649277726164,9087618902005669670419954672147926,302264220284781517201022423,90989450219105611911955673714253939524076925099482,2228552017806835285576793923036,2476144861367676229619079421405,22717170363811293078735151939853790,272040631477986096472169954,91354959443803881559828268764803782671543530692068,2466258269556732706572237544934,1355847134777367402312426716033638109027817,91545705962,35049241881443712377145271124762091,493671858133208324219337674613453370904007656660679965088390716912,285334093019179959473774065,20203666995343958978992000513089010,85080896432393562272676988942349213174,3070166259093691409269766528503,374785747035484401603124728,30830500685096632955841576960925177,1252388663997044768903163283301146961124859,295005647204103770776641020,295010370201167567222087165,17688162846152130068757161623690751]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 142362345727496621687387683891814981429995609274525563829457930105507237937925186116927718505490182394991599296888563980328982501514549458981613021498203878840287337461082601572281627170554430818516965470872794533121799731305039555963726604036034163729397237774712784570823131382105149345478367353856890299397318770285536427791246358407394893827987857234537443877816066313819192070994241246599968232324182147669722064227789108933447780548970040893742713928751818184610763517389092191333679197873873432334941082271793209739812927832018184211648594079811361325741675092843551282454907229217280552022413354316830605134129014434266673960407440428530135357723748752897598066017597722052482823061889678490435696310731960094267597921043884288799497586723415561129255743992094208650559571414039635778464942575665965302237157054801146909574446162003334128494625968992721929438950403389133333122848529048108957862609936850217124462835719768929727113131566654271587863761932075945307361840460545357748024111667361154457937488092287995002426913007771423561894296909678123316331137001130370945929827393921636871595528547115480561463032541432220050623970017638808630920036978923248771771109619849176091768652621735035621898537149144230232462804576311566427985523008172371411012679867967597137619213896540810091451250380474966973683312555393478076716248689671435385580554898696064632503495252207911991176948008060397977969899829080905699640211842790668763774108272911908881962475473255578367604546008545134787961503862233814900313034035967720915922403244920791883861308096131641217179319147261481098738214304876564326612163916749316136991712297906289265706824268093331722910333998179382201963815753876359754409708776881964248500568016944530593169927584430718081109906034119934237936689456552979411107527632095237304830490993884070504132491492301789554611265540027409355277297668254861511620176260713566527669685000271121667632651593381796395829226545933364512609700578763760749746762184261151305067863298806024992322509135501808559523079267175347897980261503298559633809974433852927097903645213990514006583729583834395919563187243065690824812935140542709819527447951234796480794892742250950226830617002947574359093200473525184660682497076915647753238033414601672858872913472807044220242854677798968724356974395405847640733627741774344448684263139301884934460667677156866024935954046839824344788682271754430167851262467070541961664118936773831652612383710060474526105276140548293846996247570071140599932750366329071495077548928076120485868790211342714327969255523065222441982607503619257823399843921731899616959617542334953396356545076637237120466757481494160587843976577699254183114570891848296314405503031857278490787615059606110297231272260731186447031464023057234555793499372366037222421239488182395038593156925194662770018907861602725136608265277875600072248607706643764721660912931124925312249708248914572779998085536660841808630272114012937390297344373013296450297921993330393526980035897468261962150681711585820672720730798251160211934242584455483825082957278510159608326913665156909457528535508504862808214284713019730246503333985385377895396850985767136476450728492881551757432423016230842828369312150078508143213534150795841403006943027584124044336369556758854232636548197050878490336811750710220647421194624843127014598980770819420098238129685018382551169164610664205990948530870427375795980036860775790274757988514179681997452050164094830430880350808886748750240900867793777646557726934679865588398140460973988486748410986877982357751931399694371047226155420026345462362146728)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [74445774203715786664649797383481400833,301058540515579529613909506,284125314881608709078588931,550804898609266247932789832295062168526313796029455881,2416730997464582618444968107531,3723878398533872664338930376205,34805427028982903952681496392343054,67797524626382444011397843746247810576,3367337155682124784364033809938,3070196483124643542324197760532,34978125583382422363669,1355847133154596370656849398475542618971679,1355848464654271575380829986612979884367392,33507511276721658901699567054593569,19798018798434926801814218594065955,33060384707474399075877,30831481242412103922122629107850790,1355847134777367443422545915224913008926247,287758586387072645086879273,1260165177169609706096111527340017896493736958324055595,10304058361208794047365393947500080,2060175245436675758910058470963,2268149173217337386396398394935,2268149173217337386396398689848,243021246520722781740604989,308312391481989175639514686,4090301392622498481252409876033,3109856503120181183866148920899,34481304688683962324103680413310532,83086161844304760256959469112122809926,10385831803404314033131170755812947,2297839181240535331791886786132,253908023169185270478725872963636600406,10304702158946406833337084407160407,411053226980487224038825563,23123185018779166221138430469643875,22717170333585490806856248589950568,34156845574283226654767691946827370,3723878398533818590357076352623,494461286267580916323982969,37192869922289237237377,696981374102545647263994027898650896244356,1372183347169914212205417025366889337888389,295011697808224143180668561,2416735828444972180931950583442,273244834714931881091112595,2515784337298918632445163085460,2416735828444918111349485739673,3773347633478683026015037693594,2416686261896018109989367488155,37192960029470452227741,304682366567314857698270879,290177470341320526220238496,304685908918776304995671715,307104351286161486278303398,232137076789023220387847849,680645826161727554313344410589044968660651,281713661888850952840027821,29518339688731844583086,51652612997558112591535,37635645810052944600752,295009336624976106724368050,2387032527107716926675613654709,301058541254202858146995896,1901671767873459075158502284985,442483380261466868974722746,459410703171512495842434747,308303831273890294772244156,454574999820961199659196093,302264220284781502705278654,379621155166037737070304959,295004614078322860752019136,165508926912646263062116769397750111937,295013469560445300578033347,272040041236183747312164548,291384329711228145885454023,499298908349725261288808136,264782796915679820830973641,454574999820965605759786698,411053227052551430178741965,3109852876490368361153159929550,3367328694677325181649181908687,4209143639198070324804252409552,3723869935610413561351290265297,162181394238419629127263435800323301074,1109328479248702872074074791635,3367348035571725408464978878164,3783298311641415384663353433813,3723878398533908750318340185814,3723874771756359772857562865367,3763488853161210071018967539416,8600633083084024112648552952438489,10142403270453049909069244167626458,10304702164991478743359784409112283,19797929666752245540180834546458332,9087618921352024811390322480586461,1388518230010332960713868485348841427574494,85080896363065285472934564519535353567,85080896432395979681468193672747458272,252582202588480234453816423091140697825,206050379892671439265848464571390041826,85080734083947566003203784101304639203,85080734083962073113039159651401113316,70456386216586847059251190246918004453,249922448552422045979533735536020299494,10883787348546303590820378558266114697666928359,680641838234351290371258127511000225193706,15612209523925131172426983630989572082039037675,124232813523199499542396869181042300533244967460588,23041728506159402204740819974921965,303477131033490219975057134,165508683404873059139980390862378835696,2476109802076023411418449387249,211586961295173613380837106,276871612173769171545464563,276871612173775768615231220,165508683404853716621960308806498918133,745384844908843942828654427370349094625029613642850038,226095842306254599969644279,2416685052527422594399930556152,2139417916241367092773257387770,2228535088418015971499210841854,11107099725437413249634414971590954603954315010,2416735833167915199338140573443,11107099723442597700296069571836114225237860102,374791651651070986844610314,1687928160582549803537793932736770232491787,9902576341868581983547284680124854869113708330,3109858921414632362678088965931,284121477454383237738667838,1355847131207257254439991392606333849050943,275663423323072194105745219,696982703574088819461061451322748981092180,1355847134452809244247543921153055932817239,149553728298259085383645154013419937630,5517609586746628378699674435837280284836905660825854025686,1355827192787280860574683349571400821120983,401548312244108902665490788277637814317702215690458103310254874605,50021930187640028452899589673013329075484359069054398443298811,3773395998924552176819246735356,9456561414633720840036373528200709227473182719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 166486413010227899336036935331788757641114763009681397648539881022883602989673432594546948167428421310499668151990788278003349153935321992639110750981286806994748671752489207387968037671187305508358687430162776169264067000890738808918374989457568709102930179605427037126530203839415921361352571096576975300906000394473604189067786343755136540387672617956792540815847062294157566949816937392012763849682459119658695284689419085267536031011561655384788133868567837667031107111317710400018022625990987928072135683954921121109883799736931057766312899928976491520391679093199520542707090805627333550185425170567489568578111952653641305626977338698794373413131266406084013700873509087852041658869587594987184940519388745960333277541975795806083862050680511150483588996673437220310933152062938798452577019543225515607397666480734675133900882353458323099752712470474814709489590055822045214589068298593811896412155219034672611408258826156316334605630587087596989220065693922502280081799291139725305110549702424721041145366514404527285236927420892555709431837982540706851306301816571866106919577516222072668222470593538255249041305789501007704686452497218123298915000694508076959860851512935017151822333092091767328477334308842861421358138635285165720849363903341002247850184505187198716184676352491919325930084064067088842541144696425728324407419990021875205987933717964721620294766316839539570845448762741214322473765066974882095682460255378260805211029202313996114811304893917871809658310957754313765678187048174883280009057420390979116159703500995719974312556258855661059377866417865678054123535692922630313007219201485054875141014051086284789785175523758532211253395759679469120124843242493445006022271284816980393292720837996427012184510928240841954172338948110683144096465494748562612593864192906383470949977885961882902332469008859851985762978700257715960379148648375911459670366058706119801850335886875493199511088174291290212837354346163945513602349726001622787983306960021157576868591509927597804449602914629909701521154262063500549597084924490885927483908567415609530124156876760423965915140474078283604052077005935129185145741941388053203723960077916333142889075323665576769139916716399378922188506003161805777657764321772077315225635112629711648759134774754011667048667460445154525372982058442297445470939732817055914612089936356972468426102216881211693352990415893403105352114713433713739513822880535929082571825285473703749315742486446926918002411170883868975553281098915147249518642312110546824369264940495421841389526213817607637573113951205196650251858277858751813482268225755110214610992581436282161012125594559310615025024041890290842844978290337324977586870473293918792052571546321862154823070251567554253433109183007835846693071669698248635622835329398885014187218791779066787164830115765902541583467240174407559082173048704164900703951413645510819999159807428356913628850034261349062535179144368308299684670630686072949020232371513972329494665951723612165369162625905256116302689897180613552371404562279724672266621465283932805152944269129131066261544594746677089049421472369789669489127495319945525544539390469756427656171314150631140620447378331496208112031002182047871466385730033100769115848764226789458743154014120418477020790681820687303021201833222633419461970720215516946196486137251735208543738340528897586665910708162346936738405646526417395656454820733585620230357005685505952263239623267197262060271682813399291102)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [297428959638095568348946485,193451598099274489729490998,51629064424252958091139634219787970311921262054414831181373502,3070244840157428127491186434111,2228535090779487476296339365952,927965128758554053046877837863546392833130854178594882,2515784337299044816803250315332,374784418923954293264588871,430393531643407235837730889,19797890041790804217986280237178956,34536502762275232358477,156867889997223168684656622728185389136,374785747035486605189783634,461828554846755158048350292,307102431815925334666125399,1822466577016127052733388955736,144236816255699510408233278015553937499,2525695107773648283055474548828,2525695110135119790055116447837,680641838234351290371258073467804696748126,3783299521305050719057461846112,25975898278440523243618,1842265156787323341012868407395,23041778062448813961316353404706916,3763488851832612035582506213478,3763492480381246611295070232679,3763488851832612105955277447272,232139437521728770345246825,15578683297769009288208008463949931,379621450331966117467988076,2387025266911683102404143882349,302263925118853128749949038,1355847134777387254089951940153198919032946,295005647258153567937765491,2387033729982698209564119113846,295005647204103773192560760,299841940742280050640724089,206050461398655715811387715161016574075,1355837826611247120556491958693208275296380,307095495515865831752835199,1230603282409491843918266367004386586009728,1372180684819442497272825114518492808093831,23041411559657060924858603296432264,19960089892662723320120210279309454,84416120086088964778120943507185508496,90989450219096306017752482955785103292149744541842,1355848464654430051051770826274790396928148,302267762492004617427722389,2297839181240535336186712072342,19797771191084109182061381291384985,10385851605610567035968202602881179,11106936363313404809835059997832906029133734047,2416716485631804297076852039840,2030447760270347919835995938980,2525699947904541684425098731685,256315298033421641660539046,30830500685095895032000235791360167,3763492480380958365525756190888,3763488853161210035821708484777,29074987333613395321002,1355847134209301477086922555155767606911147,1257898213499792219662293147821,459410260377623521054335151,2416735827854622320786284355760,90989450219106941139951433241503715519844698824882,2347411190672353560825658613940,4090275999424091667344141689015,253902021709162212166836408,291385953727318742602653882,29856974723799454220641849069543612,3723878398533872686337485447358,1916655063575693999298098441904903649042624,10304583310648117730904779124875458,139579116047406914187329197901857014482057622167747,3109815400085126236027799642309,10304058361208794047365393947599046,374793864827864733374980296,493255903213783105795989705,16632625756962519112487580998901962,1101584942323214181523537684550316764228653585261011150,8564063334952213800136677870360157295491621073,33183923690242615170442493933330644,3783299521305122741461758976214,295010370147117773816504543,128627310138254399668458335252754284172585120604385,1109328481019049873395005071589,1045415228786829455761797949068030960083174,1045415228137732917650324074786775141327079,82962884726381081770431831518869366339717467523895843103056105,3892315606715947087957032313066,3852701525458814919160260337899,3971543769230211425550576263404,4040868417629307667988055335150,3922026173857911161597739409647,3971543775429326372593704378608,3852701531657929866203388453105,3892315612915062035000160428274,4050771931744475763144120213747,3931929687973079256753804288244,1260188561508044655911585185355918483312165798616965368,31885849523972140216861078991053049,8564041564191484836883591034997231456145350906,1045417887567339584087673761923824240173307,127614975214273275823576868114226684156,15577999904083731588509743625511165,1045417888541014099398050326985730058035454,1045415228705749342203498732358870035996927,4044307957438538487271718864055841860886604652910387913690598044999936,8564166793420803048093654938728425091928105217,1017742977359196276095158683247372732075721683496018178,149088332559911633486132620839815774515560327028995,574723100131062676027248107208826841140151016480710916,295009779797226828402893062,1901694739825431200318865023239,232140471368281353145557257,28558900526089675608294316799992080,19797493857452180357076884233920790,165508845783010271029999256279255359768,70157743585575706889937388064100583965797365522713,8564177683784798918624673400602329491743908122,3723877189607782855722345996571,430406665797251917004546332,295005647258153567938289949,3367337155829698736953710190879,2416686261453080059648357343520,308312981921908126154989857,2337458097758224101335254606115,2476177510334664025948669976868,1388479678179248478311899987806571508801829,1916702915783829464412121803398435084116263,15578643707869219522916650452951337,156864482255269084122517870610877522222,32765309057824266592572,609845823354385513918893538396324890157374,2515719046891646965199987908927,5082265909347024374152627209138324537634472522453344726145255182901570,2416686261453242209030447604035,229719372543494804548067654,253898125888145605391393394132514775368,1399406600569778748039400700748216030732619,2466273990020326920764349260108,8564177691761140488618896877114587521797529933,1355839820453092243916661249156181626200401,1822460534305670535827316449618,2466271563903627561578576093523,2466271563903627561579649999188,1355847134777000967226866068661599360524635,642511599809138600658772494793726065516892,31732093114755835896157,411052931922660649335398750,1045389970696165077883289251254232043102560,232140618005263095088980321,2416724952245188803124070228322,93179293895132160626718479814010880288347396252015,1822439979614915722181572043120,4040782583748739252703300100466,19797969284462788672172973074325875,6253312222877831956798237038088492956985401567301492285814,3549170796561998199,302264220284781517737894264,90989450219105611668408276756782292017615099404674,705960024374928857476863764018101280257618022950201321941610209670,3070215825937757376390993781128,307607415238895803786696540796118208073830897204123077579794092416649469829517,513810151120622790387409294,29856974723800339790458168908751247,274490611761449387114373338842778411411,424344179097800378008347029,20643184194658585952563981906734751869258045734026904667473997741032299329453746758038,1017742977359174497359061725482584700300035361186455961,1045415227001660459301078317927423170191771,1045421208527641491422506385059194431742364,85080734143412214383964900943617302944,10884048715980237878780615327008848269375709603,93181613428562369446456248419634700405290492240304,1388479678179248478313523301285057949344177,276870284008211258962715060,422945898561475120610036291714357379327073991072025170133959844283,89162127081310108702762817161883092025619064562111,11463971551604790058553810532699351082895122881,763343777206766603599601271505574038884195854503125442,31436620943808122167748,302264663042668083249226181,8564166801397063637015568182740064318328611270,2525629820613580088514552078792,85080734143412216745436372754591621579,162184396282638649871244928518176383437,10385831803401509659648809564414416,220754733691303749959497055754860855114629517610806682199883064288484231389688,220749874807949134049569678825353750442098989030250976291781525676903640244735]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 25367997502706275584940734962743446048247603162637956228827125927474650849890835254158889658450801142652727227620238406444793508343895105360828509823475543739607740122347699312684957438310544805784603760949308343375798965441576499518721502753090770658015015087849362783249997519289160627240434717642760462648738083129160859308592798049057407198803379755560941820430257601623944448259740378012547690615989554002463119233564527167271757753898456948134474311626053340585243361371011185021371860706626696898380585482507660331857998248174898253908432255263900909409624160180026627497612699007297290928728622668486985862686716319841668261834493087298754661436825808802361351196104528674949324498279355082383174026622774979745330982397679057435175594664967889728961521271704929165991010463214253795107607374826194586210236206454597110560642539151487508295860806465546627357881681010544525457248316279304509937056640123084922572359875133879308648201181951592576530561731550839041303321603289006455433273581746010083336709734228503979933503950905235035546501870343283445701849748554050730059121498069818692436545551464969030926700070012004339869406847356232325467714036510954532917724262196673841631295039468499444213300125256071386343950834112146076223509264520622380900918136579592657445054608878940740222594492605147576736427858984629209477335202440306275424043289649850967394723292610686438071473783860052409442327038585924554554053479885327186626824732879860820513862355574363724672541600932183882640569619949408414572946641149954081413005886110637449301230699254375976517907642793692571556671717337911148980787040015533506674463611015319418549067704390980052162643365692503464125084538542397914426622857718805056932277983048747830939593994673786991525995895780518179273605611227055279665480777867715909288320218303956816533627002732760059591274234008113000762792462571370342807271227423452629812591360612809902668017957725716982142201614569123271638786943007314224688770549196816258134319343105134642977422728452663805845402314641623369420478036654675199681451018217902927699288094734778036229025422342597713981015489746847519142659844734909183445225384397066874066420553492534239589647161465441225851298536784909761495491895800362369857755110665747475252550242992116277569689869339329707391085904434483619476585097053609669717665828806834973836496739333258456307681196437630060602299849488151610759826783250431609263673108537498922904815384977925425412259604841288626481380376349833449839296277134261074052503282512062489164087281644603897863931645313826247356153733453182690032419323209415056535400382683631235531060420383849276120910752106370115820433086411574839647108543871996407202495512059174917373390867614844745360985196925892566826989562512601832731528248370097319931176172422983840703668275287501412667952755575451185151921352718486934174256520476970402428467825028778779870141940850960622827278413010211488597588920964610284954849815558978883955098295945619835697981206190830573546060408983962912160009920998743712825000540336996980844622913394972499960969070174627635703628428789921801358080043173941213049762582953209797404038214911960035971156047258337447524820766226669217281180166390966168278307921603511283901067537817112089260001573747979508043883585154283555648671483042659546004302710621482951583690170689997257066366491750124762084371347197221656110170600358375545336286231488453073530701616993084179684670176053447720172645259374307012460053752585903731200060871142560911115110317898730510580607584658657532327384217525917373380919509475785614198644394407497553)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [83086648750906405033273772788488643090,3763492480381300654490329719443,541825432549505180403346392682853325653547746485412501,2416677798529620899475105620631,10705517505221739459450819668874068204174975651,19797969280834683930516286376944292,1881881656486534715200091136678,1176143480895935566807614193949356958163691,81122975839260611464467796192116056518250876379884,232140471476325959002497773,25561298513921141591226034499226345599519724564224961752010604247433493861637636170500,1045469734842942948971585672382090871579575,295009336552918512686441402,295004613916182279050863547,422945898561475120610036291689765850128480776950408322661592507324,11374425522979302758621437750757338604854322109,2466271570988041957218947539902,28558900509164714169720502517015501,7700020933047210713162950327509996708991007496193613308883,20689959498930699710053617974125525,2297839180797813474023931683798,9024079130194548228000677892105198596098699091632443663324,11106816578602444160995754864922449938718139361,16414736981689524947233096101202041478446588900,55319407582007536081676385938640696945809236465823915007450661001571334195593904589972062140261461085703927276543]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42441292821621300719863675514815059457175139764108413712880228803920549596764082252566897528558913201371529711523727376871875366599107197117366204884389145827502507192782122466486278909757841599155358508088070503048305780210603418366647561279120281185850787234284190697854298271537572319247204370077980185923887884139033704823909365971978823149322603178943810027713803497751592597487097699158006862010053972749917340805014136160604864338538997045800955314777100285145796451484606433130018668251604166246655733991690889023453441612576643710236791405506585794483102579780826987220172889742249445984955963196551292998659992077604433924918574836639505076382944161674966221769550662735217062059014894367793562572641339989608040853887219525175751448809588530804871961897942021863661912757058874205370970277157835427063823741748135036949304590232559499250878724157705330133434369217772723588850476707462008078262412090584059073073326734659420154040528399199842796487531817548286282925865451484532036758701775096007824260780215071911222185101574356710096810554576425374824662742936063957144015837697056440050007839651393112334393080013622388175639326164603374341761192717623377366265975382789252356043602464303611131497536036381664534669836320730164481920614200721104935587996832237801220341104340363778877158958512700520107675069418668535096379337381943116771388018180172091592187925564561769179407705834199626980558997266332451966200194078833299619101580309616303360987085361922066761772119040115160852090109986163289377828657254633844616902370690373204725932357942545016310514350728681155815575387223008931371481086442750743973155436779397712222987145250365109879944214521718936433334193705664853830196902354183821698647438396380933466412539313046369927029437656482451474308748444037608922711719601616684655083225324129133457409965373602428977171365117679084700157784742134730296977829705542624844221456166484774463190048065678698533807246321666044051957444150260731322460567708896548660835160063925593826229285591471820795704037735497128938529352505812570856853117366519533317547176947247364413122747186902108702893732720459435560787384002486225294220541376014627919975872774709324671303918429403243963504647678599052549136620763256985126518077157494921393312031435833379731013203533221122793445791047431652869515161424864068351288710255613711162161489448807047085538382866624499764009123297305184072449578078945806449847974457356751415799090231190863071095690999922497647405580701456669914593257573411493346489215216563529244106562423060173538110183730873813905945174632836618413766275762044733076628129702488265198849438991584450664164865517682330827918444790166087338527738991448967160483881570889690449036027508081147123615742650410588978000475964114929596783617581961115456510909067726944732515507160398208602649094146411590589988835221741972226217)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1499435547025591410196301723831966256411745775831537775339974243907063632805967171374678942724,229721734285345357396648966,5983581026658737664371755971057958044117610245361900725256,20203696656335253334610537183454348,9024387426292149115675112204876121785485342576423749035150,4708209471101480019086526886140016498650202777024079275165,745385576194891382080589895206032121399958102891046048,579274657343784501690655370805927760746330578144090486994442527910,460776632242726119232105714733325327461847448583449356086278923436,304676020545159097721562286,20689959498928633422456391489889455,1822452069758609631605758141618,162183098000440417124711200774919562419,162181394198801920649698343957597004980,504140220032987095787775158,3763492480381408787072150283447,3773381491076774974134491948216,1045473720985308705425324419182185467094205,16771679490208831863001073639995902739199501515,3119763660248158949291610055884,162183098129191016913669207881129600206,653399306484882023295001990457479509124312,927965128758548607199779097153650015034580146392376601,2248670961509874850176664857702510758208806,84416120086088964778571294673829012775,29856974723800339790466972788237609,3525789856442185970490910319914,6302376028351860435156207082548136610742147622433454990638,162183098000445252827989659291618387249,1901694739825431200315106927922,10437957563500938634875379638372744106080216373,165508683444502856727591151859572679992,1355812569981144064679698653968166708847930,5783224519679417200450467865633304893747914277865176228839613675021627,20609305291152742067540929829414204,1355848464654251741742652527093066707772733,92816461070242425909971282864822228425846380569918,19960307762851802840660115499066688,85080734143368687593267697174912050498,259945322245334287285593411,85080734143368687593267697176254227780,1252388663997292364165018034930467882411334,127614975214273276266298725883255924041,3783299521305122723869572932939,139218781199998666204364634943507388860629688001874,22716853391916786698027702912460115,287123632921345231827787419304745280853,2416716485041508486718146389334,4708200486886075263484637953751858980217136806171339072858,422945295763513157391724687009936504603547348978755253089304749409,10304702164988673883398495185708387,307100217017585012958995812,295009337021345646195942757,12668108295968988088837211025885635939469501798,19797810808792586675075819711538536,459410260377588336681723241,10526997207429467880465131249464035163890525548,2763314297086795224292159137133,16530282385046878004605,25475944474770040463735069931808126,5983584028218662007572758268720546567684484707125618025857,85080896432356078045114555475004663173,1125473186451626883978036085197965059662990455236404624,280455170012048092291210907096286087656578205277628030794159781891156004251056,618772793472571689475932015966715171001461451925697775195465655736,1901680232715595818169282864569,202657360055726273490999169509813527276453337117453560513092978227586342790598,1719229199296576645181848832680886599118792671066724481460556621226126355000987505536386366130045139197343465109678057908215828653551,6972930175003261889302962763734020840274658550906380821580260170340469175121654269924103453323033439528756735]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 159746163720126403577680123375899849018747434804712747578383962097514579425868046164275791081831859615800212084330288754068993962256363223137549673583918778924194764321059738776790827367952717766586115063693450668481070321666900021215850699723206272359074466202260684509120617721454811583116682376042615117636584922094908606578757918698084568188584674715429759853822105398439358600383305876285658033201355499595871773787339173657461970495868370632711353227419360392653323888639987784707861050763382158488565312998546044246075700168699158137431366305922350211504990359404055633509879450021066723776269900910644300079973134994564881933217065747386825762572140032237354138270916315011765197433308449341934044124140833091814140833657435948712970965718526429305905218857028668216024470336732928225776050004228522989072628521850909079091264021739794068131102045089292729590929582453649023061844622968131725340069015618544903235375150134521170729239909544869081721389553373732289064957032436214121466743314337994424939080519137555199098486196129135249828448270623294789652480444642439329651710641345721439357685895247342869730655056354981196220128705891408680943808956119349675863909906105887136164309854757950825754503739563268184434381468918520206248841896566132182807098706201789836264183253661004951939355021558387116366817016148832481135765344973958170394307544316140947701044180605336912223273209306146189162542400162875153221821370878592817093094006377829528583202148235683530129235893315773484516797130374193769389653265920869377401783875847826735361225685884157125911629148508659928537717482925719287886742998581493422759101606248314757942225206422195840392968860500339026555592158089810970542827110085478174179342807985619417397788342726611590878478103222123381106782600301943860470905510625087893958764685143059511146485952668694100775327988353351937147236700655854637017074308138172724774665697398216042557236120871280381505292876034496347145280774332983889698623441590596060622189749585104468341116570245765148943963146674406056326121978567106927500649164941798171690207813408453230923719500457691112665168691092041510299104523103923440330370668192509616953980296534048639084046223355524876516261291908611896428434417659952235887202444480137131850773755353798865381044173782882248167588156678720684458511408881313386039406194408386532063790667726163161495913727215190799331636841383481963969318815761848512441993086749865581823976021319822567001808476650598987784663002283901701227867927539637197342615414040942122827492838729105047467633893141163597216292445101009146930058144175065426180855137418619310773024709965526279686737603193504140333863303488491836553811630586005669378323252903803815596812232972711070222590910217178572695624933676466927476271160910284493558380382017808296467412167536299202219437078413234368412670038951063918427652960565347356602459080384562850447573441806331869437166211989780875146564608461162956023876153810085096404320804435128008501703736810613472628252768383321667830723234476701414032125610091910771298284767472132523731309660056994701143133128748)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [9220256516530133904532998347753951057823971447935562950302,2588365530143005340567355758064065483312537613899270276658537229920034,315962589128772857163445345097434573428203766727994342968079361881,162181394238416000578664939465803310940,264782796915679820830812030,51629064436232523599451736029077124949644181201947007120222097,90989360950761356429988078016855611336345119631250,6302376028351681789629186304034517964889806653179252615059,295005647150034184015357844,301058541380376215480805269,295012731564508998083389334,272037974534283957713119127,308307963849053923833489304,308310325320560923475388313,247857392611126455057885082,295004613916182279050864539,2416744296976890128236850358172,1372178694709917307612052948517188137330589,1257898213499882300444222695326,170826001046115569829028405853051430815,165504464079310977698883593844226533280,3109856503267827205044978919329,10385831759876785952599403114964898,1355827192787201631203243229627764478846884,20203696703488673520364641367893925,10884048715980237878755226704331432132031293350,8276074915343749669611879468181415,10142413177600879592720896649570216,10142413177598518121249085675251625,1388479678098059412730778509784441472165802,35049241881443711800614141754648491,85080896432375420562882314982115387308,18199259345691526726125044881401754537798805421,124236203214690940100156617822187967494631274522542,705960024374928857476863753129065538767765639956521788892214667183,295011697790203145453447089,20203696709534335942368281015363507,26861305925578472138677,153549960592523462425421751,15578683325577255249032180760848313,1257898212762012445133373876155,4090226434055945436083524839357,10142324030199653918879105344382911,6866106871407123196603442947983853860703300787667429271489,11107099731419832023158040083943741470881621954,6228636631874741583281918190204686818334335718593438230485,297428516934256595875506134,2079890907517208277407187772702642121451479,295005499630151183516182488,51628990864472844497543779280043508177483271373750249435473919]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10192465338157029492281413662570027362555895049781782272837495483040429336357980369334390247571308894312410153442205260453428356249721255802462961546372400275971267257105060323315138322745808796696141442492267236806780810664055911547342086443551930595790312242299100068201956218435813761310263115291034584175719405192327737837757254396032968196981426695259222551623524527309400458791967359308739337940039699620489259967332168143423466571169568271565172060520701241067645106318555890958273450942667707966456330294768802673288031955779055238960352091103292126535350411067004327157898521405310076094406444862304772586143566027154375161006883687922382163681785728187644366994095845144513781134762342145128316714673304267418301875016909655931788488589524951865144771501237603170297465365277333098668529601365456676281901045793433588488230802924128821343338203734113010311531283752802615627303166618957581797629595012661782995344263868691438652523562502991772791466236151428420014794973944110569692039941936625394819047834853389952522347177165970515939744018183932860006851624066795984986781408671254394535092734637158056698884732943645277331032015748473220232590611507706042682234972430693366279549934873579198225531188514042160212529392354681769952753634949770763396657486750961935659870292743251734280112389484212468236299580023844658441798783808473623628244626118630110926035919267162240928446980428639311229544305527072194819196487817992754523450446443830952429274859670165747999547984886451478347270286281868115517086674177410732758407544700146240825184213346575271445446867393712911631548798706609244129363143611338924946480912511564324497483622501548357750679969130167142826761782918327105433680345030709098907433504212565464025375055736797183127025184141406078920332205598487186501116583060200407690194519745913871599258472488443351076262915816240742168342300427095482221883167618493119812509144789485557965295125654031772762104662931322306551691430739347346883148480678045781230734928025198261813181106662811186531613728205507594887637364185153429058653031616755029844210088798832043786230747524105436844087663973792089254064744984432224570843942460165342842867897708615912862613678861779427253193631277774731369009553638244770158365059051656506443578075712521649432934825307834928115386191214825624135561829524937560554324421330396671709186355828284480900966404296086742946898942749479233057369927498326634627732479404355882817817822995047326548732552854621099727130006024020356045757375748946210855184962126887725930145044809475041111585427780760065424462674890310791684004257115901600204563652710655945414227287034266190529655891498603278030101090302343325067457670267283526476885505013273981810457604007470176103415480736238409498182889513724426200576292338038346511180333507549720692453383423960066221617027286412746980267727774610912707639250828400861029120724661286931062009589895993218783005609734728102941749617632107074888)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [295009779797193833925486599,90989360999762017266603216755581554806519742081126,165508683008689931655800597485149038696,165508683008689931655818611883658520735,6302376028351681789629186304034517964890022825961366399139,46773717464514481059191273753346394406285044623587,1017742977582198282897980161944188125007675701120411878,2268149173217337386396398954727,9024387426292149115675112204876121785485342506050709399784,37192960029470453770474,29856974723800339790458168640317675,70157119137484900790769870810821612426302574504172,3773396000990839734438347647213,10304702155318891090317716774365422,73927757105603656424429091122974814969769567316044064298838260,297428516988302005459691765,303466651949645713753876907,41966082559642138776234767129777862630343351755971028244011625398303369667,6302376028351770992609980426437952424934115679651916327364,1904778086533587781378572063891574610888615749572783005810850762896832132874676735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1776498718079093701624814332980087251934311281271952275583211129248696434640839289964956930545138894912165506789368374134591682811626361441367081199024793066272721639704617470228327877090978810849157416687305578501188013846573089940582990668561870358538463964480987910372809709030695276489508730685536537269585986282397505948897434815808674902555360719639311406301525206186973609705088900053938509385632283922224523096772264875553810402555684406388319973823914590109048584673665713158270930586458914903452130517753125591238119149408416101785395154723186504466206058277320322925317743395352902308936766468476786462595038956578308383342390243683017240105973171949328935103527387898534884055394214834003646200043788983276161145240753298889738649981637647269232359774509647192883979681534794305607716715431504938084196561727592768890399927477776519571927741394793614478836833470669899859084589140788891444662683298913353392236359931077537348060874128405676400309497242974998454526470267344488519228657529800825879220116500988077278468913828236261280751490459968867877720230763189018362777423290597088015072626631080187418923358268730773361732549476166064128250046708011685319625223487132700449017989931918495544467145380077802945107760043718787465762181989161699028950069768657572717879053843547929059155561582327682378250810280198015351908062852522093566463870083295293423039253998316161289400159111739471938390367039372555081609278611014477194065519608843751578422838574811437481751189352206789724474259875794315809858519681247880481974405063149329391963220420423998734545910360309878893738203723605429282169178657612229206237345579209282950013233933318601886804882737031502067254113079050371459237613654001320312705947962780978985679130684540300079257727199605350883531215443496140752096961824848578372196903884895471791831817850001914423191276202993202928585583497237472484271309863598579490391534744855019847962056169238525565137229719987720285718020089019858303147244561184801710271099739604201881151365932494088335109276255108919174203665088348459423817314489340065659471406000634562987250781209095623039236893073792990137483963869898823501779227972220840329921772094749852303620448673499659384913250936008670180161194324086152108152647597926931827664511965400032492350057973734146785472389872204836805128616777976735338393779430251974174341815324104228700259059019743336610785863686590452325242011883775151642867033926969554234214066310475806097986595074244056033875480382439943873418908969125504139123147309439853995374878276358160954302915467974044781545529812323120582460056327485565258886825093504931403799454461244267266536362680927828739901051132785500060740410407131379646952823059571277225218396521737179909155865340417912064162877937000722639871859737050250526586167683432261101536546749)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [422945697694207596612730362981918877027490866098387280935294773773,76734430544409790058003468433990717315016251138179983305026064,4468072241212074516,30507200387757775583611032619199000,1125473186451626883978036085197965059717035851130284638,422945295763528123168267942553997928821988451201567461548040825509,276870726730069027991956187,11463971551604627779462686693076286362866395928,2525669720921750189604904676121,2476177510334555939558418131738,20203696656334220010673421640706843,332930419039297170540693713831586152987677688552219378943365485969004367457182,422945295763381454902159773404571098347064989121942374898153204717,90989450219106275389772149755640831098341042433013,3464767863698364966909907685838533279737613940995155072187546504965111,70711527274587149457612052419224980371339342683480471582551035,308312391463996776758848508,13470880679266367778733855908855084480144550909,57053166815767150806343834023799357934491691650441416911629311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 36415778783271408486108358201148711470801180261482947555813188717032121132064707778524542309535361250637631708961772504169242504913782785908749103481419041996777133109482026349379895091099319561781913395561711743771980894715140061866792855857947486262086625248690952505199906092286875744629333527170110993984398852023985875127650087063664376599447741518391591658217304696198527795996340046636039727391698082195385949325113740209012950896237381272729015574589609156690349972071971640900128550006327742974253065312849290346360616953520022168449442263509330064267342622045705648268482255457526558887774910056653864559471884012737935198516729723948687061093208473326907669934277020944318821187527675289163944717843390492711132648957511209952681507309259899270083927120845509953511387143386434473907787856721300896619470686263592802108024638677659614905966401325060800771229374813086088585844284228215833599932791131589015307920748315684866391700609913881235072087386180838866172399399232689244787802991921397205749376063272092533331610392718352315917717120227363267577726252364916066698998632097755622324519320555675116698453650391955499337586773901178738110954692670554242782737281880684791165047681839155359873085998651216453925826729387793100642631537641611549659917321304352685564088045011347091736348334924783675157343873716964586045599150715786974512865561766826030596784942671148191779426977023057342249211317546853902029378651262928716927473921883831078163858790428025993992157581222061255917143279209303515780537233537328160385942664827213609653612414944740565686613852878408852579189261395586329070850099955038230382842936134841225596434087926432069108255489764986208109468152247701654197416084470859410424921444830906398026266190181367670332680146886091193600563495986644632322607676398086572913003065464081576948928272206202415416132219043136287270231628386517679346691528384718637257795706326247285447932804951739027435732552744378036545241290662628907943553962833047716937024031624783803128583082092532439779049217837517985810484879973316589264979004778492435472233794375786970696481709084224863496652217199394555008142294520322294050723704035849731635933505447392093942108438548502996282932262393605159493963840754108084620306997026617713709738252852666805897246476201578748890206549607077179535584503474425189488979009009449837439912858706617867958101351819045912656295902223324394108890832584516995627227058257039213013273818866830868790068990682093667773171224923123803498559248329198315061522325929614152254251065772886695918855092669475404049271691981139461924415985972388523059306494515717581172305691483924593188710921509093202018264674565057268989937634771908721061494838483985991170405298672057896489122011650567688827244080545272092853812494369872283762218720332902578527752)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2060145019782139935793348881752,290170533230540537913683289,270827720116710870238637404,290170533230544937033936221,19797979183146072394007623774645598,19797979183146072393871284064365919,30912848579830808992089977644920161,2297877871589706013921539566950,5709671415985387303434368606771769558005460330,8564101457212512303560775245461622608483265899,696981374102704114470388257062384223169906,696982703330828668123036808334367241252245,253902020209834387849921975551245954455,304684728327155587584372147,33060384707474399079861,6302376028349719291384608384787970329198067456699091824119,10520321574518044160742742027072053963873802529840810208761,51629064424240900479624202285244398258696501331302931151891967]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 28742638188031235042945225255562664791040962129870781090976210319895324038697022376758850785338916857392597336458081066790973018944852477760766289962373985904131395004490547601571302916835254395673109796949262943698146113894683739211780091154188129392485788276172524879733450394264145559698380389424707127410981462884056052836508915517404748847641230599589401001647157371160498732051711220621761148663072253517656072387271597899784384889946257662599607706654947982198970784493870243026713605676983826134113574827298562522977439096372473827877885390959057251203324547742009662015102472660442355634259975244408776338970889614572384100347302430013649326014726226544482318277087560936207372688922720988400553511353025512504993105279105035601233066547599179282136329178169627900365653374002524126011453563956713441933464943136467830084910834665672759964294362940660537027766794829211142850501311684002741623067010592647570862230250008529057469809960901491750850994305049339421395828988080670466491976853075467146322653767801242475562949527468801951568179489837817300395987623162754737708102796864839971907443579921395659092729146054514522342356565773941527712378180976985863532368971820985324919263870379032462009448868419976074307783862046843477475751430544880292905675542399298254582105348942181162124639256959181358012634561340869070326069678362672394139677735756951983882635275181263816117373679849371384740829245549912429404381875910240894911793003330462504783667708367936608228895760471425600109699063492119755277473283707509775851084326350843610365656881933769817940490096963454430826947263301208499773508447276047944401987648787265363917817502507342253380931400085988371396567433123760402431879700412676743639938993002593015196206482924397185763719282862831822062748333335188590726801065016407953717897591240207367410057317307290616305138929133257287123946105655041345940055762759691242633888020173239043918138078019578552543842336879230519203455691282688911961263633665188303622052886127490927146430959002571527796710178011934825432705820129865911636392225488949991950962193916561252590276632528211448037345612184414783320191525856774899701000918895826137240712002262306232605233564899244095134508999186032121999619469137520694353083427953654072978954198503085452238157002774644258083544755229670417472001253377338538523927503823039080442794042903173022388566128429899839805610173640236133805637802650223980151739847089017504095926124676253651877454314253765084465807097791697037805923254203379574345002148144134864631588845564607676432769729420447265959124128972749681099231279076045743374744617214785514144085150990903982887270320003901238083129129190497882919905184096965706997746276455211973156625401081146131685913285747383729735607940876082210059093051583121123794078596530110342226795775122310980288381809914662719729699390048)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [295011108070930515604155906,93912721102680553042976135591778993129677038464515,1733309506597703723539610971653,3109852884902137712962876288518,679631951825651350890094951176906342563858513391726030494179143184,249914985616125770868377612486201552402,3723878398533872721526152506900,20852783346543937684947298684775958,308310325320560923475488279,11107099725437737976175302757718468674631773732,180784176036588914836150370941794528806,2416735828444972180933292764712,10385851615281973592885236000534057,154206675261193696308501428277889609258,2515784337299044733235534769707,422945697694222581391605108078198659364703444333373615553928670771,304684285605361614123314762,13827757945297775428563046353684904472483704420,3525793483662492838916586090086,336095397918854265183121000,295005647204103772118822507,295005056854223827994553965,368631591080424694888637039356013812607348513493004977283280055957,139218647145058385238069830888149735989216531951299,4044307961255114455027606929605663479953927654720903976010629800668871,51629064424257342596051626927244477403736107158966702913269479,2367221859996695764190116359913,6228762358285271203920420366513895917538060514447413227243,11240904194632077657321082475800988474730753772,2297839181240535336194228268781,70455412472758985807693058785398697710,718427444933294495371173667334943295648321167453761266,1219699620616174538411790343837157956595443,92085487222346917742787943030063242167071763607287,109624755009618986355878185130193069588076818607865,232516635369984094764140965130928816939056036935600360210338976272441620213521,1101548406923457380891829640977314503966432852513926999,6228804268306134036570182151927231104790276646309555253088,769331915147197910281200284832654512215351461614202738,38633452650197260167986761445207309030608379800124515329576547132007848999138863866383727963502356036353325150112,16772011690213524925641199232271284586276335522,2069085621009077348776968584234575009329071,1047161832409701859512761679233931440531026481983827162034389623826894941683965062928382472128,51627593057905236218329403700437935342616548587069392643076044,51629064424257342596051626927244477437595032209356282613641185,11151673993242281233981927000241254135883444196,28383378332834185214045733268258093799488151919727729615249200804034162685,422944693210810380726531224927931481630913051120416009674075156479]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1264361720648513324403816927742624718993135417309826001935271687311224393047637651017997703522495117033193898849056256521759341886127747123356939078149788747515649964017212695434555638272815702895973759160126109603714903283271373532599570194918832707308277263689091815495550970830750540809946825404270437845339368260832881553605519061178236091333225656832132226823986303699858100054733807341392971849590778942907098096284093538432113031563943536511473798158096150495248076792525080852676327360694802759031801210181020065116433045380580376740981545700079071105731771688577315381574788706739615109215564622377111692017424382169002780817547437827716647548105722088738838804320805166712941409705196773315448567308685146745787432736490826380004907694120609596741178823519694161003594428505481084076033928436593939547194316422482001540330246895628025295946204876071932068154115020930069644463747472096075659613226612381006612502846483812193005231611977261849193756954281244639492815328051434800869264983480441803336888054483398687121879844270493907023782443041536149392398459332117727010456481565186719393798004318682264623532841684619805176575369734786555731335042683691417608938442481128147901399663736122539124200279772401890033503280147835603880337975391217913000047419530529033553566186142746733156620708396445728473057604773997737109782661189634388036990399428384652056951019714132142291166633410269078118293665944395454925863774662970147259975267451750205891478148677451694096391747587688566808724046755834235350050320288287609480750190080473402244241608050606183464303385581543538585643377181241851467233859269810139337255049723261506196455269790606558068509819267486743191924361998472991687491171806801000650192163343458135528442892317259442454523404204669248575747245691715990200513158178957788480998348219899576559124388869773356064176366050438451150620305003677366598879544924159020900080869299786723768152906137000678244242593830283305994630221346440437657234723303431426694363455851356750915697825534960620601495399351650404980081001590987236979646948570007166911479208308365203915047580068657169519391991548770096697374176020397448743829222950504951945920152633849017172741086862069234749116875976318387942568588333692717513318925325954291163847892643433493940931733732200353221723643502414165909847887239600360696010515383030779257976142179355708642651942106489336828472292597310078402766981155628416165754151608948765823505090677394035565995742357554108932409563432135750362819335112580902336642718006968458709176906353912713435609206672033251685221190828364635033455560289966668028445600944824830576500087469071416687589635005952701924702806950056454212083466912927922365981161912565634055493144143427703423331909004641199288019750081866568520053602470608231775959167415944920904236098552326605237335316015572068425999739170550338971220138672834836721768780405096751411939633719887108285088324467179780079360077245273785522849089543254576430491253114113823992319933)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302376028351726391119583365142148120573255264025942339751,1546370693509470987077466575958852003049640,1546370695132143046400389236936033060925609,12667977638175212568261912241304455170168074412,1140483179039874647282862383534287843208089793624322224,85080734143396498348309954738367803569,147561671156641343425593460808686710964,696982703574227486887171208517129172660405,33797804220431612358838,10214906555372179884173631266926971568894521528,696982703573979861394791169946106867527867,379621155166037741365801158,3070244840157410102094338928839,165508683444502856727807335636802744520,252573928226992393530623672071119352013,380830082102672624698437838,2074467659890801874198526896598601539760340,1140479156787891978470469882222822871968327109416038615,165508683008697186391436011189112418521,307102579389785554091520218,422945295886136745903777234591319896907727930960442749795427070175,90989360912649731334892480455498215131932511973605,422945697694222581391604863071571568558831545265471591213770486021,127827493537130698130728754001357106318750488815314259491021333203564423405881411314659632,760349158389154083798788191783417378767474258846069114,10036511498106447496366191210879540590138110333,1047162827238336943915966851509837269997585693020280381951921062070755543761557801094809039256,1047161832409701858608578138685879112189783773275116164593975644852277702545734426146173268387,15603927260781852297675038564710787542626656323430346876895273085795291449299393491383,1263270388984785598512645420380541576819129,3464771155511071386742488572586755759400224675148048578677616413684201,19797533476369140695613594427765229,28383405305945691188850582598113420469228990094146508713817361555271889406,232135009168202183385461247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 70989062529658819086583523309326745139871827853411676807316893870671871987696598697068436117143125757938576331943473844545289226383828709318802242683840988935136842044127883923942543767364953387110931038604831970874332529019952277535061608564600738318591939229269196657808324275878854614893280209056204888668037953750207976060802837339863973695426389346665112013088173376150641614252735471101751868764084719803130456939745094172446985545275906655257853044244075780744643639980138345473460228840495437059460413033428349585038547512802748099498810383090278968188052776436835140186143900110467468194624554678899979560160341916010683677443420410014994906075017081203162751104747777964153886884689179000965790368318648546356395799336185944913024358320960629577572399086971765760569062318961540809229156883820230652998045176697564436469063455078674454833619067635897629142241968530874861507657239163126321975172168272855648276785481304054281512637545871526928128879556204612404516863911473590790993637711410731105188806263576367409443122979044830833698271744452393977023169683815245799032733582747103912446927942293925593654703718409383721074405495760848529243337193199932161149380334604853860178568733724867542382753490420534666859118036262525923756416543491013813437925203853317164058071543164687989276709284536022110739433250646866565859899621346117251304539113238981636591630421615856197085634741660272186421662545012597505017266425732297315303237084862515027056300516626738515453317827399162350886252217461086779308208991885476875190747031461906787601294250670947698862236968501975102002332090913415285611126198546537580134944857929214348973264989705771439209174714468588255897039888950134016406625056035492344689783339808034015047542997714152920867549879847246338657747982660921220010699309908793771717252688322319062040541740421169398268212157664160821706637059639793318782366086502274988999241584379731529348460585843675059890374511391907222719161489951624573279665291914263531704871315336944607099115830938699078363465613594501369422336112794821611933164844297502694679871715872805406596925508607580675381923711976532121035233737015712252807633368322998235339384719484460067354162179329048251496688375269225410809823645953007233025057616714809906648962566512236777616265910641520710986179333456344385923225028963434539626603109519205326902576781378445937384984901703162252991464781977772041995037385010338270221223831292737793122270088073289434802826267519121778956544059343658487258304147341603074966854077773111089170383294437465228726553328992960085195328435677113142992234489742074973652272329541703699243294092598581776117327882692819445970022192762814012907635145239736529930268805532306609150286561610179838054513521404295826510993895681702543981525591465485636962177462169372771184995651940764591856349724787684958300257919194164)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [25477222188486942923629927127134768,273244834823031467629720113,1267801730861713412171815629367,1372180684819442497272825006425504413004424,1904778991159352433353493831348731523964278410471002875716448894468169528163349169,90989450219102950210332855687229615136680429236921,3437794748976920248248177668603167574469123997323755683600779583599387,1822459324789465032247671534392,137396319766231857243824705307110675236265627628352,5983569059884803091683890205939658771923273944041546330977,6302376028349719269605870502829603984785022541034133828524,2109692848188682590625582429103,24340010752750362258767647353648049,1312271049821400737251371363850716199269299,3525891407391751382429267538868,699378006488970927140152129851788232155826767128329454353442354103,232135009168210984311370680,19310735823123213016855819340985273,1140479156787891978470469882211942539591795446843683770,83085918475215905487503445102160294845,4583602358974267508604042205738715916682016782696225024615795995227076,15603927260781852284188483212979742607086091568390173567364165997078180141722007155706,3464767863899232366133470839537323065091822080502024617837394580648958,523483327700178613155836927]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12268071482153976441196432858529001011150088868815993452805710949147765419819867550500205013875248360794604570586312921473176042553821467735035786696530624825410339623778929630393924806454913038018343826777392048477249004052598243589568080093487440805468028615490570484283937025194364820883002814744401684041374517417443098520557829909616055012307087213042116747073514123048635457944936322169908777958638005981654570240523033052575824707332073939220920984597833655538274678615936723383555647938292281429805661547376260101056578068852659714571627349959913727542500905508952184360296806274938621511407828106746127200661304849082487243399214135873972643122110519700764402821437031876639455626168369608344681040790234068736936561753850555021834730878470893670457060706143324858060506747867116656813305614419582379434416379046413560460135818191542719842915855715329525904203639377638554697916236492164455472455815393328895483832228111183991355737563993792522157479851974605356336136633377380303602966884789695449506824824876191275753172087956570915304671276943337859234110358704730450568590832655002789253427691915886018474915861246231555119743614183292691143113712241841952692858248644424668441982339804288123302951044767313906201286279451250633459078182551660160847505267329777761146256456845895143028708493721749830601120564595363735025895110322826737883427273558180232223670324746109775320367265362065261582239302145802616486967895781052984644477011250909506304219679020658374885731626396817062016428361869943162028687880236653319684618048491890418309795271542181300565338791029302885733611854751631132542068481291411455845482924907290672244227469165385659951170070591741125241112485743990539466754798366792498307264613047118403122054880605647492310808067868566178250106328028778949693946264709926145152554665356186815703180863347979597239634893314711353891238520766381909210533407001078233998529561761971120185272978729534111139203136693746388507400286787997101522484307400210657529557810920698547724859607701356114354244930288524058234624079803636854994987115460703996594022646378873152281916541339830825528348769177304096123209557038938151281169300121078766221626848781330973508697262851501160133721809361730205612772403055184763855564814611597064809370485772084294715165738991674937032791723380178970465100590370491020174176550876522122373517876595821856524282278471253378894222904909505476100250702320855712042605335219266107076724761545951083769169166118220288784664317903641210561360161559030208382600526780977548190772784506531950392244656866096340153569013265253496800587211140288567623045459284161527033979728967706125178536433638564675469930384423746131408053737193708989287232050333513994302195784940934201614865474900824042855869087018015909572629959742088264337074382251027662369131602055120690248709304708339889034903322993845862481)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3464771155511071386758567186927349338107526196266062003816842671338560,19797731541939723078021076520547432,2416716485631858346870792434861,680636519618447659082907559281480765584751,3464771155511071386760029000976566827892827320605323053539651226613107,2525695110135119783458046686581,1938410545323262848902126572510722506503542,2416716485041508486719488570743,51629064424252592715730301492760315428029779203097635834475897,256321348637542010306770298,422945295886136745903598812290859342753577732991588362309239485836,1257898212318335824243342095757,1881894954818214500703236732314,8478225336303714968150597785439821726705792958669583365458337109075213028006326451652967120418253,469168769728474205125573305646375445004351499382177083036794302022252778837118308190801358475671391505903196631381503]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1258152133781682327074960290133404175239875139757199496784155625827585860704340619001510921659348538837999338862113444805700356978272204859007733868505826880892825127590406530993766313560263401095446066980781215561788706850315854524655830763638888900489269733430003768540386568024757895039479562945221594096892157083934300914880998175830398575037787436419458439764952366713872410880306632571324961297946838680530910046872556646104965175800606988984853298759241455578865185785015623398050562395006924142167596216708877678234823102665876757564208827421805060633087025890998835287429571306715228416893426214421881816491978526553589589027429768916458976341776935448942892503843966895768117918733892813009853757709559695598190059117615111130973666031171972340238148447848062122377368612799207016626905298529384469903908747415287846064415570010622284883738821753472554425329167626585441644488523173494468732398396320065742409607733427337171554602389561396528247273212014693545396527116261053224948921284175245192040729547688695054875542544661045216000604667494330843983244040870505794000347538882262186349887713648430573521599934519307539867593376794739243174274024175398530076891809606481375189953840299328378382140157201256865204182208928840421657476116086684987332836648086238406415387216594122550383051935750870860590561441776769496115834170862789363180870726728436697423724068623335117669666193989607498097571787051502810617648336413232008484231242458304965125536621011201367663078562077294060549103826839071018319524149006642050094935816095176122031230130108498495819674289791361614048919432853482538043539734414094906018545870961929236376411274137484024301106632917668465794734287455377228877531389255248550456694721582362819795898361373614125721368634170935347631026798671418106408523820992601748509453749657491049810268290495552951655347351336480935088925154124707846251423795365939713455164685154522340720053024410130605141230767263278645528975137001735942403425745015365403584809287964135082940362601270171647033357996127265810075764076755931667874510108210209266043486419113499037354100997131610411753456874136079236532345007973782902484072794503178212174320627172355779713679585341148274655309260704880073046951246606566525602822182513852179147565009983673395560661051822052691285805096381447368671820496153544016258981230092377010596669470296328060433889948802886531769406144090280313577668113883624872140457166926014022358480602548784934546397163003901817689803455866260998772763211000138523326050022463371036379545434131113731474605343976071614927286496549209729575335967616128243527669118080832188301954016805400225847600546039550812238352172158146006857861810655705820975147899671683911818838176104128432875359042785801087086569458829495776298117871945347633510828609149)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2416730996874286876269943764517,2416739461273719729719708137000,167502525002367305317672434099403535915,85373291807730593356068049417017867971049097861900091798009396,3783299521305122776650426037814,51629064424240900256611301794058826880687496522060392645441085,93912721102680553042976118666373139327043528209986,473909547334149812540028483,304676020473101509591971397,2387028896198043255503705388615,19797741476890780271250157168899656,299849024472097779043284665,308310177638429583765124795,167503093424890599681239890301616797376,3525793483219644803378754762433,9902576341868581983547284680286984455699052227,9902576341870610244315900287194822543465789125,2525678185025909017308501948102,167502768906336941254513107145596221128,2069085620035521687802869211678606472689353,2139382856949876410758161676007,85080409535713575534448358878604605161,91354736343760529034220729444330356048765036541754,51629064424258438722279625105244456299557488617195522378086248,307100218206544119268915049,83086567591542922374357945816909789034,291384920277302867188103021,82219057465772380330477606240522297601128587605870,575683305415470304607661968676399188831916949990942184107142672559851703197249740483913020487657583163253,151547570252265553403373234118261651319,28383378332830970234530492118125161705136693409458730202156563393340684241,70273907758990562757006378383978403264948842993002158010645013259220237341981614174704183813451200505,8578361954808348205118034096925195587166426124805305543120713155815530939939000552381607914158079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 80302665906536643025075223536503595124341950164256404035204505413846157654133160455972187537927824862374606733285419733270893354542050314051830092252784165778134402344601231742791912950762083836063855428821261967932669587626692319689528547167682853320224965655341653452113544911687089304816320682018903446219079416169059035972246322865068781815578104156907925341070761216195925397841705077942900168640442017653424171685355337858479804034831397504260544985950062555286494673280156633851744908769644301261520099535770820802277992837793669791522909592257942671202884647987555335860269219694134218800759798262261659497186835903014450642813006828339115062982231332180732406563084578538360414884196320058910059691401252164518022895115844218005440865872403222296000410667944830397663401400594273784454261736072113936757093261813485969901369196201544723817276105199355255428718442262970177220736138014844716242079094829987661102092115417963275800261622621203070503491599346496065135759710223976661966017028388019895562138754473394103047071821530955607616720972271035100792960699752676556936916777143599963778808666409210230979846188223959635071719988428251430005225556341801104433175244870487774100029677398784094090113014630426675039547238543428610516930120529477923294062159408610951618199773168451729786391069012081523961639328283098757964081680655984745533243052821696939677749355512713805966290755478666519537805358644583427456114385133447535268965532773958491862955156919972183357218131128363408585088756280554591305163338961788482826943465983530893164802672120460507597048317159334726898123144311295489576982934176266259101979079899088743602715970936110235213681874079878175351300442878126810307450924680557122299795102017139842997858787461147411070615799119040298340680996856555213847994902462153064776404424178172049061456395274899824621533079201406809126043140231289308720156305133850720848673206798895976882889204928743850492977016806762877965502048122977980178559176280700335156955358651593839045383988460348247387618939904365625916989594170782290020908289673087736293936474406192403299372194563580696079560399414609000574629161790877162117144566882561995298393007808187987914370418958340591974258861327035139106540516206422260828969114535544806544629994144858624971084396793166879414073896063320676751119696899794702064626720199562166388039228997229536940688685664774259391932231208911487727624651310663837143761899550335395322596547090284490521278637680247488756743631396212910206018588398540554165408167627965667148914087001754409989458600206824867203836359228658628754329383201823671224292004181422307201638367465081530201712343323630037484146941346250764817852583207042835577975129482886235706519187755254180530077846629179973204296873292438813481132026827689933019104932146852473752424749200220124705243722859486305634677903783594490535830267214521105833470887350092546487596219132882301581009992006508375396789718859579681098241298929)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [261154690966963866065614893,6302376028349719269605871314155702322704218115531948865789,1687995944719072365668985378733415807531263,2476164204180808097877741123840,2416691097156358493951907248389,76738991254134389039796247067680256345210323833075318873897231,2387025266911773189790659459344,301058836564314606005336337,2981110748332759654290761333010,13828062789775710001088009932119039520344324373,302259497341767516307962134,769333011273159090528060364114941891575032851819575575,2466271562870555819464691693848,167502525319324692124102191981284440348,1230602618687999219108479152696937492265246,304677644092602646525294881,11240904201946239534567874542024647284098218278,19797969280834093634738913020623143,175075022477890157152207682214109750803112428757698315454404615467280131406620018443335979,232137075798055372184140076,1361291649078012085359843089529713775884590,252571494337839955330280902384207968559,1219710258334838891068355997659837873010994,22717170333585490824870647099406644,2971186667128732985183248464182,2466271569954772120498770590007,2258274672583627942038856710456,162184315271867868249004999025422350653,286549955481134224069638463,15254224195458713541794656292780352,1238086328017407707915699927364,31584104822205691115845,2228560484715800073144789154118,90989360950785950555513375953896791134334231787849,18824057038719933631408865756592458,1383067065187906646401663890903797273213260,91354959443803881235151217673148041576384122861907,2416716484598732565962380065108,85080896432393559910628975008767981911,27585225986601521151314490605484376,696981373615817339209939120385329359108442,1267801728500530170732697532764,696981373615926283982157780998709385902430,1388518230497209830032462206716756895021407,1238086333625290016693999679841,85080409565408413800796561580231375204,2228535090779595582482363758950,3109858921119466405711731145063,696981374102832860234769138482382531115368,769333011273159090528060463153772256189479749088622954,769333011273159090528060463153772256189479749088622956,93912721102680553042976118666373139298456225888621,2525629821499131894841713506670,277154422952923298767151708064971569521,459410260233473144847776114,286549217377184074394122611,276872350151616285113727348,232141652212138812049340789,232140471296223737095272822,232140471224095774313167223,19148496369050663838468216095914360,19148496369051549390322921769417081,19148496369051549390270145211283834,304677644146914148392286587,30107896884559181429116,15578752650219602876309153001126269,37192960029470448073086,304684728561435147316410751,34535439787401395222912,290170534095339424681736577,19148496354543554003092665999440258,286543756852674894866299267,232139881000369397924510084,232140471224161745010833797,232138700336730668893878662,276872349935443502999943559,291386101679608872731818376,291379459914943037265295753,232139881108508565539535242,291379459914956231404829067,291386101247263308504250764,291386101787695263788710285,286550103253245176680167822,232141356848038860350175631,232141356775963674126203280,232139585888532598009248145,247858129832294062021294482,20203696656335105760668918731913620,19148496367843361548555433010411925,167502525477800362327216208232658155926,475136182460442759760329116,484807589017359793157978525,494478995574276826555627934,479971885738901276459153823,165508926912646263062116760573470718368,37192960029468032154017,167503093424890599386037849565607410082,304684728399065841694849444,37192905966481294408101,11330139817942382129306217776968309190312737191,1372183347169914212205416664885400001493417,19067366730638566166198817048115627,304684728561435151879813549,19797899911457358106510806322919854,1372180684819442497272825114500898470934959,16633477576990554415985973850945968,19797533476369583633666135802919345,4050771934844069234673156012467,165508683008698395317381757370287667636,18580588888059896830336919777196469,20446570575221151417792416057670070,19797533475160657814053705651468727,34978161645170424461753,34977837320018503055802,82962884744342205919201043844837200020002259935513431456758205,20447154959093090745365942255401406,167502768906336941254513107143444838847,19797741476888418943878138688879040,167502525002367304874716382547309672898,86604008479782674370668352692182930051038663064003,3763492480381300654498920675780,2466273990020272877568820820421,3109777922941762106782305302982,3119760032732722245079463246279,680645826161727554313344897034982282672584,127614975154847317939380184832885930443,92816059580574361578065351428816922702934546856397,15577900838654786720336648629008846,127614163531601055678312773031934704079,127614488228432588200351466005399157200,1236243318414406206763265006525355989836213385880025554,493270070439323704448006611,473927257325489637652707796,479971886423562783526238677,470300479866645750128589270,489643292980479816923888087,484807589702021300225063385,493270070511390095652698586,478762960676014545556224475,484807589774087691429755356,475136183217170658032105949,127616029998616332367294552665055312350,3892315615719255397562290452959,1045415230003843352996321075293932646808032,15577940457572337426774320805460449,127614488228418078286394785477276645858,15577940472081513693895267054533091,15577900837447484358381668963334629,127616029879760787607634872989960813030,127614488228443470303939665923268065767,1851263690213724078240344193877598519572969,127616192158830149749253019072460208619,70157654388041425697276561763165243890509867661805,4040868419843187223391062997486,127614975214273275823504801724095740399,127614487970920505485937615154801195504,60264884848223842010313375735204991476347883262073214295226866,1272161182876387139500201484814552190291458146564487668,127615056294389252417695153436982524405,1764282553663550397814659251660285756095388857382953043673808678069423942140074923006259051007]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 69771429440029935562612328924532495801199378633373163238984594106115281132600793429422261339725266082337564373440492843466433873693582787072758047230635905083625307687750847806935824562912360158391657683872035539044047784269291789474838531318951576395047053647124613231350269171835072360221951380134451719673112344072456319242519605058966490750443927311585492209243617014345046723756497669329346856273084263317090596104509030772420253322830866186293021523729568317589547098600077118831540940966154906546913759984340021285200941271111100858536080361686480583125529685791679657141337150184997848017149767952337823901782232142053439311736393844493854258287589152017204665232936515533576832396599458479412867818523045934117337811571720390715645045428422843144524395931641547691563494075756231597319614083614243723718370114538036384627371042185214998386857732575700520053724686355579097666559954394608871859925970694258995048499553010289940034126128759607165342168006414117051471364643136750146867224977834765258791274348148773405472238009008127091455551385791693664317399382410943403414990278616792234007846301824545651998527892374388638397388466352486936675567851830885619759385734665198795039542486088013128051920419108214664002923493595818121408453866140313148966877000157166933944564013946462811874988856125310013120434193010350812399852980228654459666221261937586331724719336385733171231455029593760909320293276524447964165224975636728334948499173553277240438235744873984588447633002434751524010206314079156649179725007619974066854701289282126597194906120104720411611113789702267848564605612982865230374509411132813492439812534651641437552794521790220991578626762501645498902644094323855377498932748639610562978298892723882079248877898519788853467399707542829983046039898046473228121318394021140506208259115562260005188520337740384095593647604884490673803099540613554011963879584954304109071181802113716977419059933497545965858272569293844133774027962235122201878892147975426703714363630475461271776389616282824608144659066072330380978114318992060900182996739226740134798713118939974106621468108047589684059575890286935927271905947544618690241540742606177815277456643181327816452388698768976875362129439688340893845553838864194617071509103609676442176513396906922887830144754611166060645560125781121425046323721768426925279895401535305810288377111633810947142297310696739847862549972438896671358218616823758074597787692946992190838433600017622330539660748667053615508238799003362955256377475507479956031221219236444945113596100923117213802104095336941706233575140556371593689582829251021158058376206789964587863462499366473459870425757571672900023704256609811268790043428895865002801807854979950947952412723209106567921472806273425760462754300765095066517554141152080866391316393868576351279770198795206429983404480789705674117002892743126815529093133447480079338754181078099582639825605553711840542597737496796997072269988778229833847730591806809954686991223546993370825275901499075039392529423699581748103526109996268775640819420994804715337156736788771298513769698106079017719444193260356880380573798316194573852486351414105391361664468956531567692621895542332214259652644880420439676583885063759714473728665207909291464087110113110568980476857662215056281305664186114518657398185203157310609654648457628256911788877706593615162708988975753498623277381893087660860155100892689033961884135106386440314009176558049005922717502740186901288496996719668322077053561251251529384581424495767041470756481011813288)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9342667549354536019291272486007612200623694487225797229067,34156746505225290970786595963877900,304677641894839427003234829,1383075042016412920180415109650096919067154,92816594765805311530956490062846807131882357668376,2495977296375096620244014643737,754365042254696018383667387512190742294460996917836318,4090275999424091673941211462176,127614163769315770942289491918337096225,127614163670260012813214046738741017125,34805288373654612761776108930775590,3109834742898240070094595471912,696982703574217583366856853408537700710954,83085512609118574784933910580807907885,680645826161727554313344698854611398048302,4169501750285561473739338234416,127614488228438632829233309186500213297,310730685608816438249798194,4576211425201863221,232140616978440181561408054,76740609760987851803560341701909681418725053524543965073193532,270827720638989863851309630,30992789678531565426005931521194559,10304702158944044785323150825929280,20203696656334219812319323355494979,24339891873029890508270741239020165,2317687327707719158852453022362,301058540389441356652198557,19797533476369583633666135802919582,2436561008569273250905637698208,6302376030178915915004013328962954431862514506730667162312,33945864616762796948172,379611415068972046080719567,1862087913304042560185091046096,3464771155511095906671142694450114270694986983411634414713423184968402,11330085398019331247321220783020614499950410451,1687995946017542724742188712394883097901780,11240904201946239534567874542024647281946835669,10127305266643335683496221172465478517476278211088035756758,21371462704820575824244101832777069189833060151086220148242750911533219165846364797655,696981374102783355931824569079836967975640,11329998260472631148445881274816175637263268573,304677642777650522117651166,301057655846588686485732063,291380788206617160766241504,153552027870888401300798177,127616273427145655672845688442488142590,17688390663389494602636020538161920,3070244840157428127490381036290,2387036148129485328607315802883,2525666087502454565110855285509,13381971624003563297959823989270695592199371530,301058541290275639657806604,2080014540567569833150925644613477519571725,5709671416650001093292444353842937426285738766,14929656102436279525083733486222097,7601752612737607811669547053758627838434506500152254085908,499301269460948690666634005,3783299521305122719464814525207,1045417888459884459773189443845650398231320,34481215554580920413755260468083481,19797741455132477205904000393689885,1328619227943672996296959893883611592538913,33945864616762796948260,298640689542953398819928874,249914985616125778837641376060657122100,2446464529326170044689982733112,2525689066096335495486969789265,270827720044578493034314578,37192960009647294954355,10884054157173983929105442677552309715316259702,850126277130914881896612023194734628237969880559205241,15603927256252980763486076121412009497851327385243219620959983629929076254106725563284,51629064433239366685145884949375561048691884794050324823194555,276872350151616307126090685,36750364191117461699520,256944842139579890513477907164969128754063107885975688991994208831288354454469,164179455012915898329297010299433401287,232140471296223759107636168,2446464529326170044689982208969,282920816586847323932343243,162183098000440417124458994789687245772,256944842139579890513477907164969128754045827597492102624745767735914783751121,23041778044314926414897535674629084,57422857576380110752263989514656475259858727877408017553221264185552278825152442516193862882757046161407562300384,3464767863899305937893880692263945929630660798968203734909472337738728,2466271569954862256273999838185,93912721102680553042976118666373139289657179913195,93912721102680553042976118666374742623904034896876,20852832867764610695612968948743150,381752032256565313801753248860184697338107031184010241202523170984540699966744606253431167607276345976323728227613694,127614975214273273462069341113122274303]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 206342422332366601871697439115445781405767713783350972951913268184876913490981518899165384404323760404678954672135432323747374859586202359874026125737011889030971476994334770802769916399732099723171479449921371300565770078218771701449308645317589291610434716335874520272427589208430237355277252976956341590197620200807432182947660334525099812008725528969064359903996946567212951827777389785673220931484002087618685324219629332274473997484377356034635127161574315311551693066085549862379610751988878712763977899217338788580287755257558543755317096983391912354020780271179297249692694103182656244999979122698551373375434046687434748013423583799385754922166035666516793225408998842059174667249746193770342632932727040773093089875888074761586256988864857170082590907305454775101386581423261387934528450204904268585412404555365851435748883336849936716788511691368950386742997602957484575924602766714007837068273615457757523887605842657769392084488573616380888152178357977828880284520742202552987437425693637337579728667330509685336225482947835188006289802926170205680924001577989578166227627869025903682591719066872834126351208735366220979520091210337603039416018967819572357351422868465960394664482793599563156690139998834607374855852605504059964949975739164910999959810803611622853315564801075386638615917025104574929836470728981239246196522125163625266072926314003245530899477986454786662739144332490918229032106706337251962205960170253232615640546608103673184596082827318350443106203214616736555993014574198887503710810675324296687229211128104932552995188004826190806999157170813718030397975155965124079049697631538486343267086203097953050786626005971671237712918621632644522950786481911848170387395740192206749258564397526039886195220205697866624463399463691504687436534887023110477568296607599330787339985392979589038997105198113325700397083087967080894576612378793514880555844903860584032449186916535999082358264293263021168118160779525359625473285285815820987259131522359520015566136895024729300681708859537549373281858653671790008695261651758611425429675153388581899955213413356822270104958255573873185108861923870081891141632370429876452260923743061729935432267728989510267673439911911421183592725267271790580685443880044138537121308014409097728284958066288274555557127137693175193120663408293263273899492471680130012831750112857856235171328581731537488975970151280726680076554522794035470360434216512547213086240077625822646944276977833047992165761017037996973353621213775657369954822492419551341457415121075931831617455996105965805597902861078719826538132008045627668549973144017829495199935939963023250098323508067691783726817591243903402195921600947637506078088918172474073405001087897392113464336843723425861908058346132447053284918917367842666951147545447408901698113095825840733770404357768131531831287687887304991562374698437229811623444126158347985985979879439717436567315938508256115972880674650401414007514570076618529540785909749895999514899696081880947679933029141664302142613343164783115744940967204503109175500454406927176555851648231932391127772152958990148735511360869526134717549082622993593198421563452416599229089699444708603615098934070721517539631259960925823094496395323299408555405886908)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1556451664237289712627877739443825472649164507871743771872305305238395734866946955119130623049,272037974930653506043428041,8564477174141454544058284523454543496356478292,15603927256252980763486072907462277376424803462359798133946572851439376009708339772777,6302382017585882471185288275852668980032974091841161838020,34536232493511633550789,8564041554220570829142302652349755406967553478,2466254643222392087803586428359,232140471224124361615490505,19797533476369140695613616439705037,19797533476369583633679352491687376,1045415228786770024964078385263516754460113,27452034149688306286036,291386101481450489127517654,2278081712621916259063003364823,1219719562930948034764309080835206035488218,1045427857994480340233488604118344894922203,2436553755900015493228981960156,1344958098549119567596820428321615413001693,2317700629729882789383269006814,2268163682245922360590442970591,2525695108216388159634749996512,2466254644403037800105506782689,1328614574347375814909092237896666904018403,34805427035030336991898036299480548,301056475002731210129554918,2387036154918914054213941640679,19797899911457358160626569618800104,308312538623541226846043625,1938474340558704874062212580968800921468395,25557074188146460631675569630526956,227993065104934349131499269221541230043184663186733986236762416691944201567736,1938474340558704874062212580944608443416058,39316930698214051464730528213008884808375406428009483013121582594551365117,2816385694547809645503260809494965861001834542748819378861636239664526190474870270,225978577118619173048359864348710845951]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 72377000781057726170909340634179789024632799904604059666028459467798579641003141314824345914385385500318124164120454734966136000204477997886548482391828028210055698136176986260516299818261986297523036431567233095578749532561090430489806382100178073437326174766817845712519850971972450393670356343488635311552802581376097059102871964097675682655766393053601682589469235680676359041029435036540851995883927396317394703492941593567684551019117002128191999326633466696979519887519664855396097901165020922737124628180999254969789906499919836674584124447163816036986992451362138153437397230142206423350894739401962142156831174789702966746797031255842569073381688728242034924987439867947897787774508168614623183310242532565978795573999406486784238648128730089830421303738566046426913026524096971122585639707984532349797937184247419248744905142319996133121181432079070228844790868320084028785411035160293851771579695392781016048109626142201268358465175513728079731161773989084261779688044863207342872464026034205297476797164767971669598034385400486229560781536945395772291297279779212180355692111141229936265646510322974114437619541779698752695122131971748957157161564259313233326253638481296294848023880847489535043254198707102745981692874230930155013832277677301816705105112086274236839371133725045295521571061513111392709699429856260314515077240547796039905466984615160662037242549397722683765804549092056690744532214148131570918843375674798905108613052678885481006399912681258775844497070902518553161543598436114045388235002048294422582912555904351372428871725368292666334792228724130869253429896404801167963864059101622805341890276500324181931907852699859783321382481507261712201871772502410086514972947894586233505673827943419852339174070773453978003904531922838152686642622004978199712232324175981621318420697409204465338402831925530740287906786524301484468402742653568536985787492616403942873904474088934373408089150403590990898324301483227174794259303619601332647067498510622227215047997058089474797904013153100471199781694671320871591052638286719185810514717966806758497099764501986253681618841062744624189210109192016081784035346353861894251606877024231515015233639008558995220488554929018525591981386533309861301944230107305150748146301597317135704242924245795684711120058373143785617735893652727266898317008448653025501027775897999894486939454225701888617328677272391046349064400159017532640318743091864887717101878668645286353531850554726841093809681968264678355650870093420958974404762430085687002486085948142950561336122404162465512223529964798775237079229010242318354485236633507438809432363584631954841586574446096432627801447332889420546491964929674405070231636419873552346736431504711189878356024938799977452146793336961688727229946192855189352733179724088567395977152452106645519193307285037051563997790105444391587324251090520020066866038315509591577172541207677)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [15577940457572337426820509152198198,1938474340558784110688535874320283033812576,51629064424240900568827183077987478951918195095207865687654390,32616654078583680450551,8564498919645877843521743814880394553989185529,46495232270088809311549548102600364567997850239468008696760002171003092991]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 220157144098933221254099474548418414591382370357455663852488220428137423380681822457295105211375459169784785413017004776695492347374309492798422563646245634995846840412988534394159372009691846884197235732622385384432135074062405532894760637255898460968483963821477797880513697045431253087291431689879812334300112392625002831592154487196751395534716778218513941044341228534962548578768362365513247150408767944884609327833959563724431391495368381613118728651810869007920346313956527299802464095860511003299365227300513159080440562392342725684777365326210719970677911974457064317115354370805829139183169659795769199883861503236629140887726094078907423711190623554295740247661329822288117143951322594692610148739079279637441583309753374124892681532510238374337195639886186864159841200309365571949313046057823933570549355577743101213443652970184496675724351185516005979728525204843017755270115040179063609239158581203218501504244999398501301347291249113240372048433623871818884391906437555133573206605018278044639146218092079276670600013086019765318263071405597379764030964155284783902026638928930047119482648587137923650881650519048309163287514446400746889952955075574179378450870163801224674790859212641092279220343535313996634261791047490240413449530236580346274933539745708434163570343923319253703495888819164264388618442854461049483981415148660038724077453747940468211189529264036931642212710579685689035652368822589610172975486109740651948137025263995292328997200683032604529867784547540501427822570605482243458901779172947141700885859592462912000627218882433628607689031088812037621481808628310834574471109582136178194363506012693884140200558219934754193957936333701157602427120084443887937274519025975915682215109765664323008626017175465881188605607519472327187139101358307909092708511833723364617419492182046954333148747741795072404144557805673088815296560516244977701736623241704899401217459790509415855750635810884731397030813761418902291105813284017253105785261622005043263682315964505043356088781510731408984995687960400940102813909379888195014541063182892258642849469858681667781549456751079488183654777825114887919572126052722737335384999537407096137205192241072859686425113844231103407887693089019266695491266371233909879543275039228614173372076144760845290563364471418737878983536171284103981824223722690500883993499494853795659100863825903903256046925209516179308997878227221360795486105384094621831069713209956505051487688031353023155517430670771208041816284618731334440624367262700522629004731348350244035658846797613947959027905842873653531543678679506502029218504720196392362602890245560237840969691097137910302158095573296918869733439774037968099428551823114648287934403992379292040024104499307730021054496968527981238501362224982768143820068975067117881919333)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6302376028349719307718161996824610783831442922122337239125,696981374102783342633197795423546388791382,37635807906655520178263,1328614574915491267409345690714395243462746,89162350121431196292600107611692528535012961697892,162185370066125327062785836501350498408,28337477783860356857961,93912542413559501513489294734833156756759244488827,2466271570988150175555963371644,51629064424240900256611291159179858351837964546873913303285995,11107110622449090968312586885000076257164017902,93912721102680553042976118666373139289657179914479,91354825628435678941967628133215771361986356461815,3464767862893620878558492685297060263946872696249154378207603672924562,1901694740268315196471377936788,301056475002685020172206485,3783299521304600310704133357974,301056917670499597967966617,83083889986636094340876362341111611804,270832296386564773354946973,1546370692859918862853756888931442360992158,2416691098189592370070018867615,8564041564191484747745862249042101017487589792,304685909207006681147392418,291386101679666081696858532,162183098188616975388143654111007883688,642511601512920429697062198036067888284073,17526121473371511968435389931471275,162184071793820941010116706114607104429,30911541161600395100841839816393134,301056475146855194298433967,162184964378319172772461361541666587057,278086146560290307428073906,1143455502731183456435861761287048111644763196685435333,15416493386689754228425211498807750,302263925118857541829083591,2693845784153945568554172957129,1045427857994480340232307688251654090605003,2317695794469416295812518920652,162183098000436789904368345338230096333,19797533475160657814029516395659727,70157654437044080700433655393844610705089325449681,23042055352555132662802367977931218,422945295886136759423871663699035509772057656007189518611173523964,166172485690398457189837073250744975869,3424327942291421230636473778483797169547796169438132778112435507315199]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3603508824893820042337899287656792242129300390155725551820481390596246374569513373489340665266163842416889402094891508595931059260278612381337200696490924038613651818733045395219831064137650514879113708697879927304480640456859807212397918513013586059552915666451492181994136078697111962108606409033696663610033041302039729059875976718180775167674666014997001674938696747185222074610359843250734309161699865966489642762946440298223109394910249728101772577600434845012308578206202886037715693175736792242759316557699829420295492982209839744538870854110639481572604716513175255159525563078100164845514633585442282347543179784165820610929410289829639781224858946179268768175923309534072566313298484996291049208497311044375311978311054177829944482685812792856141579709680570704311884359378534472435805741879054952912109324019639212392943883023136038629170128241350095191759061184582853326724271037886507137057441870164252465484423304365090189944266475205299788364910955600033884368957475223671913993214701191673902263347549976001830729741091038929886959435434135180052924578024615160583403164000295319693281987929752944246165312127889073786420545975290530039926326053848967366510708254639384828129927886419194041590003722017457229439869822291791529290576311565911536274371667915144832068816200300368789594827501354169535699540473622223692918244881027508020134589503310148397615557856488555454357976582690304327755152666462477935175006140580134437070189452251863584652392117441064083822764101684260705653225318478912191766498432291878445773991595773048163284260092086747820394990337312813561681175454030872791246974938252775886076756518920460874125681593657814510846963582270185614322814497979859330013362382206103262124436227811655770283102295841997183401720720910417808337237613310420426450759158931549912703496553385860050131704137176606403106636500215724855933326495754491055032577097576063432154729160671279559463809262516176500253456164687352753106282396387932654704487635842171008988742416108618734395315992212070692710623042816804674007217019772531353904029166223098738157680326774588788579574035493228172221611275057320789038540928298114285785499398932920179376472452435677029754320602280758769019238550406644531272136555160744148568326880795655026400648295357131681434745192485965027799881189294357883454593324337107045671214112402886924254085114785309448441388999697571289758886422771940501291190282904026711329165726753571107864512206335821367232894170523174184074406365110553525418907562295890815877257458162451939855379565758450874733459182335616370801161049139500454606957668002786245757229449353281514451615071930365115911402670949053487263397944575148077145493511656538055815122893740096853880416864157241564929300375807405973114640053443128212730615822800717698160110526883822257824027979573661378380305002678798284757782185023917074493279271992004616345170202822267772563486894762109505871798183739125276810090440828798396)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422945295886136759422934977954852522968974449356258247432601518689,2515726301037292877067958862434,310722272109935036528083559,85080734083962072817891212690069275243,127614163670260012812997849763612901998,16949611783395188794495026658153098056706212468,459410703171459715525689976,281713513864487812422713977,153541412285613834478348480810370220670,2416739461568921667099473134207,19797969280830551067170644640678528,19797899911457505734579183186625156,19797899945311118176718737043899015,769333742381089168845860385235921506351547260834071176,25475914766627096899858909533487762,422945295763528123168490955455818991485676189812221172827460387475,1045471064151890058146764542398777581683350,25475944477188039748974507700699799,68302468633620555693655387490267070788376840359877465552339612,680643165433878291637018535608583059194528,162185370026511245805869840486692307617,3763492480381408793662777606819,1901701994708388323206026904228,25151356591633120091309050243629734,83085512609118574784699723400453341863,1238086333625290016694536684205,257529537037775644066333358,1328619228187190657304275178594025630352050,3773347629936782056476167652019,1904776276398500349369254742928653982855709675143664352412158592247496104064369363,1372167394162136839938143574407342161969945,5983581033600870441693544345658479483286255714583870620522,6302376030178915697223298499562330561746911313901470532592,422945295886136757596057931291225092287701268436546392688690119674,51628990864466631153103211918009146685232854891552211655607295]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 248484161563252179080021666186516095983720053594254547443069768091425024146005224346560576947269022944494583481894903275668442982195948603212113536579486855081160859374075054583799325475165897944592540141534716553351214438461166252192357464670210371049378023652005781249345647699621072280890998191703383057848612677890892150193933797485486092789302461834289731051550773628309850564414119721017089013224811012693432265112228930475741147278796936243564251962089353607562797634070583187144921810699044735934817016519853861588660745413880472347683467716437343335701348534629246434955249410438662109517599224987822888768773052516262679241660080727201573964342354115095239055005844260897085689502146179850872760586278908393163586287437709611157244795031403489538090461811876828367986887626188819770811325026294636596005045269133931866120527358484312694813483504597164986156470012863439169707058515023767238600024502398026882416019712452926724516933948934188866043676041451750950958987704579359786536942716895828523491292687297217257585807536963270947233996210829748358655152300342228566735251155061652049417857974810629773876094310972170420212414629036182259097384615700234891677375431292385777913844894246401628099200033480860055932530041239041218189173015843829197464441267857209886485887433744444839447037813938782704707195524586772454408497406517197986499264708473581696184027561095978757601136296677522745833590708784143449211315508735247201763586550014475143921409954676390087813034207561706469001404840053894544926865091259348808404645318656546387627259100522842892151003660187981273618667640518793108782492887380882979872451104286846377498872040120652792490327936284045515134408775339949843579115361748489969936694395808565665459829508643672620955798586502239701801556145459573752886450064063510045461278851642702733715533638645609933329809177238259562549817076365510689129437715825836159897535659371615492795535899949299416184052461373416004543762533727388859784727409714504356704518777956010522957872268558470931205103334604716792335690340733300023750826269918015178370320318709462284145225613794787931656953291880503441208380672626273064093056688498751525714317635988989262550787383105951673700045868672996546857774498512165066786478105380323036949890338697912409085588533370080730783725164897045376908734061075604989751801576537181913843588821183256584588325103935730499020988289279011613228966305860501903543993567979752022550581119201286616691589908070404377161182991464757926607380382722082825427202293705998372020715536799268892064065647841907886533655756352042189877816163761041579456882095312835705236497341860702317678534396958989895233001817651493249964459116060537702137666902173444971491706659504960010412405565683900238701250075694742743436386977450985932757787490541914571498124213831303436610549710076820202110061187812779387799428052594603877950997778851435426523125633407124)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6302376030178915648215991441719770861125481646909335454871,34156746505225290970793193033647256,310731571484877536777749657,6302376030178915648218649978959837075402256422546007049452,1399406601624573022427013221220409900287214,1383075040069103486712565381982068866467060,6302376030178915648215991441719770868799993758297824871797,85080896432379053391773967959612081528,4209147265975529168691776636368,51629064439225678774419249656690644497146233735700858801145342,11374741344233142927625930397369629291861591551]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 4360944094136544174876880670837754975633486444888998957494242568680759845845900149964519046693029928966405621484929629220599570861102540636465660117936714803014283179660960296946885273783899655150223527219028552253421303424194850041969369116030732748576613689570857026967877637459265778153122449969898120231605817436335245504374031951650516487456327732454042013181421497187556636957466251946937191751944467377319647801532845693017565879008430564132285406471923942962375806806697198147175914737151772483830610840805413890188227703005166123832668077939439270725165992451872712734619381437454496444647265905920805927582339666612167103317377019743272735951078133816105226341575064305424726697922459395025910932286943160509443940313924600250279389029062643937095928645617714017453365037299394518732649800387863100597667661521725352374505792851193516290417484486106803234178960779183338776145424649132945264872577297104263031629171015827412641911067321266906024213057106104502508533911886265990400838063464157976823987553888273423030083313041244960229125251005565701529886452780675296254520929045408782220531140568788867458409798694254654544148717602348584094983445666576916144333976074130907708935705996726178473705945823592216299650148089473649348857350663362248943695560931366043650793083041264137417950950041076343383500556392662898575112586134757511599027266148334337074076342288310017737599323365332533459796670109712948389383876469624288156055025444651608495799498266789581492770960130143758404931552406267084974161088812303317708701350384725807909670988032691243696448175705666568825605606058755815214493315162611659084809192309611502567373319798787004807396162187559348914303296313361939242392300892434470637544337866997235675075712002959423472689885254786993192137767305543637152927593347360711964046935846343695636936994849018997989037695262596936139553721187526372606797840812137661907397930231645981983906929390962781994677115074762858474620499865418863716536309154725061902538532814030528802173075414633430155818914429500718462331355656326458518651520378952672270238658921788247441338509221642758653097316055329071782318092266911191061218358167768836374923514210062137057947048307551916297011899813179786701909465358109948352889556187777182706902973067525731531274707613026805838043132230954531613223869517847084497502502758321964466834931823901309493465986819256376003890465925925944951837838628525035898468572266756799236337742575000333195236720773107156891424653587771952329310839649030784246197769081602103122672543262769213711183374796457435358098469224647190637833794387404629429089961531085704339674886591068497575250019256829753304791445173131311766958266242957162330275617979660661557296357454962316077724868258988822458220024903076061006484768430224201631412536799154790339591893604226099688849336017)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [769333011496449664088866142788057966445981645277153183,51629138007992933809115511298450490452611815178071205638752207,51227329919181465502682640696288331282281369152751479480666067,50624581027024648459051034529547567476311846401000005642405853,3437807916629479959740220969604534750761798014642588357346015221663726,6179752435454767637918622469791548290836974543351029188596,3437807916629479959740221014287700890602927900541481896628088272340983,8211194358270344089933650184893326951281903623369425726363195383102904422846902863391885194840063]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 16724109441314720070834373466458366531362542242630877239538748783783336404070509928772887971095322973368309397456300103281370782151483949474092376801651936607360161690794733666130542973908654190737974929950088781149396432426532929878157994581557545038693853266753280007229714913030846040352373371910497111594824321771647672204746843199075544959123113498604200244658180867872637733737413247417764016449279113028451262538617932894350996165420820843641777037916055525971595365397451668076305988477954227980757496826639150294543069354770257212907825453381424710370474244266894680879950807270092222203466790911689888756541642842353515985042382924901190049153203367970710208373509912113566394107675452991156267960184110938284041196444608923223237867376620987683047826995173946080497273057416764223351040219275337252962964244968547272558843290805399310110565517882887979107159219947047358351647857755248639594622300284378824202601222893895996845024699478039096484728409283587329119078724597162561856840497965001657245602319896900241817839916128079300770219478882477733634398927739651166454242022563597407966551813753454127758839468167093473215198881551778508712974738095287019325649644900049350215892398898720882175229262742952646728543571679701186288180163327762704086932815679522871064062037477423410996636333706003346408259447845392404887208727956681802281231710975222073672087009930288486125454821651767946667471700836640732638964744874780442569988773991506398684082080655633682415232616187976804023752623663376408683885156518341664065983069022273134463722924512919503389421643666512520722476298793906900376570620307764834344878468809099153249401134781432231027870116993582725804328864845918130364098324175606086113874958889342240800240574283275710064083453731668756505812538859208848011505605375200334261945948731222105474429410407692553894532979794246506603372090261963290438568976377276461378101789318627814800840933108233916684121414078049645725653440352437078577129128161087182941780956733435621112105595532530982996805802585420817446081471670955329806332731196111055315927725819436265527432222064734449925119501346838477398826280006621216004502716139355008892768550677484403585715094792552861828815079887438534991101755046804996991237128594434438675782463637469368864155256994895379738388233717016799333382088768671677804788003982348094847741583382017981207286603389850742701360681868134373982407282878056965628040986164646199326771140077783835216984572430679658355520653021224638213886499451481345252762520734597874132257816645847652663081878321328452081202185850756801985844266632831699861333466099343231606943904882939240357572369169532463682228609745755685421172777343626388837468038954487220468952818145576746751333423922938914004959273289965414304727856)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93912721129937703135847917820807857150805190559977,85080734083962077393206224299293133036,8564509849893042432369527083070680216254630129,162184964348589266507362880291885566196,10304702158946406833266715662993658,1901694739825431200318865033468,236630168525242201011784164345737693437,304684285785520988621424894,37192905966452840253695,310728914865500546450606339,19311191453972050033440985976948996,286549217142820971910416645,232139881000296830157080838,232139881108383221213972743,308311357635548745169914120,310731571052531972550183178,232139881108508578425096459,288967954225904319668963596,272039155828466208938674446,232139881000369410810071311,37192905946661630953745,18256070323517890667673397472807187,304684285785505571028781332,156864482255269082794244136127687969046,9342799277788475936881546679734475055307186261464381671703,162184964348563874342280047457881573656,11240904197958393258210020288417544820120537369,754365042254652460246615996019052315536574943866571034,2495973667679122206547114379547,304685908342177009932192029,286549217611371267902949666,422945295763381456729081465122716439277019694681055161789533047075,11240817081016917921086887577441036410641860900,162184639830041654480621563963454277925,281713514260855157166197031,1328616569487701233505252158358749165144362,162184639830041651381370361614226704688,11151712112845908795969853706225105007651342692,769334107756482154725697773261724714403074847139613038,162184964348592895055781237046336571760,51629138007992568433836847001212921779181936997524302885472743,316485695103997243966440853019732246219745083386663803742902831754858685743799806228357499709029141531994692701309439]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3245833961445286787464864177797538653054066238004263444450381497181113669386408735845067274190911447656257863302599151890737558441993640327820758079318486394618435168902702514980209572221924745264274724267765315565765875677981296012819690284108198064859769655030169733305548748397888181315287467869896530597511650931234784749422954468818513335278084227161054889194666970442331969011448068400267882960587453696454572671486674533173438556647140765720854398908434110755373076335685486948799070987976889817187091701010226240781742574762366411227073128481248435978806200216087815845715076328327177933459348390842539877103943682569416670264775049747718319284720483405373753034302367037393519508243858035394643381336462807642316905181083472217792965058990268566978683769779417021454100408715970125194860536663903816262979973409372770765557648310624711448183657629333257835328434358114456976487531957581026135919231581363605627203042323111805806820277869276171898833329708113074899224293899755149060566829223322327387455230505535196375252065283842236777644006626043187047046355289444271712801048882732871048919959846302866438536281818715015492332716572438021573111916792804308458921610693281674770877775098332838782684896346768054411022535446271394521978167729269676410319414625585818304444908779539934180112429485021725950562337626197619836609794398771586538590892228117027019603825111886588194676489797181617206549448709693096196832601894285748804129131648027516006334387448448536768886516969222854736565223438347939486957738610989747220045335460104758582672759656703972749199396277186802975766054526137459295645901010761477619476005659719857465712237856101522117770183845485059143230951029565851384510033896582947848067349840224220150169990080773879854913128291521545338325943575503931101843054244402112497362992534176741861009919793870153699313562536904187503678847615989323239043935777443354019897085704431765769127219048212790217323584661456807141551132097250982264300926992354262042034871244725897192832975539532831300922197320252034345547630880388205165096725150737617695028376516604484401599422513082914569607588860475274229017910856994060500786654098164285303978138475388165805203016717235415380746890675648853946357696795857140318935288585804936732738935469168991275566965332409951571710781906591271899180161928125213798052009275450107165264348711589410176134972356394899411323645020807271987539554331788842181762818787270077823677216640579874119865425567898349314116235663533303775370866910985591924791054883477998357710917838446964703741495154760768409201200628759268397288402218907817350908640319033207598232293188452076597983298831017216121234061235806951496215932500479835096214483286539375400405970336448548961951156389863376582141018839892677924435876633905727212725134132822066129017277470819629820182640119450398598728977725152264136882421628197984330720894970434135646484128797916795146319649700869783917761117902181733443587835967072944981364839946450709)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93912854950742447931791813279883734671802336463390,1328619228187190665770298213200332681398825,1361292982525135342608057955099587144337963,2773092081736095763897082104365,3464767862894430137983045102758283112685214751210049671341374526376503,51629064424250400463301528394135604277568059775933424421751358,33832327020620519869034866662001215,232140471170096582067505728,11463955216056848527325185280625944627648580161,104508518465452480920612734015632680148686273727044,6964234460794819238041802235358240446922477626059955718727,4248712981639218249496684776009,232139437827973541248027210,11240817057755103466392471987203005883161659983,13827725268220773033545479928693613296663972434,1328617898715766343064653407192881602906713,23041728536384761556603573106821723,430395450176852902573918814,76740512034488952141418406791144581120182030544107210550332010,34156746505225290970793199476394603,7356553326199199464149581998926380889080499465769812380268,33507808469375222360948313726896751,3464767862893620878558492685280724715275125211545164857069597426109061,19797533475160214785915977588951687,769333011273273432049567125888778321752887449803999899,170821376151561765933099530592654903972,162184396332182851500184553888617089701,5122794709896850564105124128869085238308979437046631645955539806374582,33650320221073265674961,93912721102680553042976118666373139289657179917011,162184396332181639475113787487749688022,11463955212729559697628920292270876239323908823,93912721102701821502214991583533110959764166068960,287722630375361980193807332738481258377439772952462581153702579351726182857922357231737284493154601982672572645067698111293213695]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 157722796399437445203177996565627783837715827362583117722564100335537808478229302383230122807135941391715405201479041517270715458951858847020259211097540883323697079884906835557457311946212394487882341724973167785535620296445214536712052337047737268290600711887402354744619805486251890668671029295099274186714608313256520711792543950220184548736386419834441733028387489513465638255389749684492040460778678154505978187856699833703863201653584344115250227992907667694371582442812253711044826178790367854644334428136865136275730828535418036537000247715584151512740086361633753768307595362044513332742916712533590345670669986492792447118274860111439662287562040506432778985040570725552946181402979475170096855876181466284672424068691012224489877676890650687461914839863527895121936221297333916303592434683843102411134492707205773264362873607689693803020491237702717692105124219142903719413691968860403413794047279756843188302583541301060970635806502259536167732697156493716727970507615006246419207537683956944569156812843938600454951584348532458268286429366596500163745595361959647943116747886630898402386917952203761909081103988423622611241378550053093683684680915223610600011862457883173410421497528111770301820863087070512813690316731262318228429999672453999923406992260268176497426203130312454888726544438906272011778678005004488988635636167742793612965160239733490626747266526288783031704829413857535452767660332890785172635582731947041827726114440045387930192815550253949204092997602024425110270865999536274742953673466880832647256257774399351552618323323803307560842405086920870382948963767034294796453423626719824297891241754806503553813931058862775003271480166700861708419215636033647515820235596951470110926780847526274778012942738281497620496381349029616406103786274301380351169640162512775565570718838787507565648672389314164481818053989639263145987433230159969440408148388721772728927522989768931378775479215410592382689561182875687877524047071919472507484657791049462008018379182481107558144296331374355687287822179672462886122804927341761873492620338419919814749415539461689391260039124908551579318403232671125029834786029134723477981021999518208133972324664102204349147377717254439242649760729914236255395894135187252908787728689881057633615895396551424252478244033363471553322472185470016981480880843950436615702042030110744383509359334172386169242753721849615848819916508579422089169609299838454563120628916778280123267335511485207124043379691493614854959480124737787669954191327178728255081833908040825730388499969531114859284670991015055726180463686813205694358587176216383115102224149894281398881278597917165574474224786146261261019834806503462446290983419047223330300555460870165393567712145234279147737127536360538579473953734159296939595679866416833530627690954407429370690614204061326147813434765211850005855337514536317)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [295011698492808666714131565,11463955212729559697628920292270876239323909231,75731663545176750080986001413318334134322173650631269834083459,152212184270029132565012031057438329989,3723874771756359779454902062215,93912721102680553042976115026018858834905311136905,62275151591065686717489914343932090946783063189706690605796491,1901701996184650253465426480268,75532071649232427530670786448960449170429531791327425862585488,93912721102680553042976136800261856699356560673938,769333011273300654638920800956183837464511578620480659,769333011273278876567437860894521591193825586749295764,510158041834010105589677378305491689036046853650167303428258057365,93912721102701821502214991583088731724553827306646,422945295763381457825475334734371390800673196763849622095666269335,51629064424252959161744193773840066634622932267381546812361880,11463955212729559697628920291262017143550430362,19797533475160214875998965252639914,156864482255276337972475302389176749232,28885518618802798897955009057836212,1372146124567043428439913637485483140730037,628634369961124949003454839026070959138200328619950478577261006008,37044521275773773958329,36454928037952054381754,36454639807575902670011,232141947360030813906291900,310727143239333995910024381,288961608239590436782492862,20284846157406093997267266570308799,769333011273159096509667692684685949160658776045309120,310731128745075759460109505,295011993694783429874470083,1045430517748625375835326268994460822293701,51629064424240900479624202285406528766785544089631730028170438,2069044407152732944269426957560816620162248,769333011273159090528060334293146491503502110751640777,769333011273159090528060334293146491575559704789568714,769333011273159090528060334369308965857309118696443083,769333011273159090528060334293145310641625829252779213,93912721102680553042976115026018786735526878497998,769333011273159090528060334369313541154262348140039375,93912721102680553042976115030888817242979821341904,93912721102680553042976115026018444446562035223761,769333011273159090528060334293144130050005109693730002,93912721102680553042976115026018444446562035485907,769333011273159090528060334330623339629607996804156628,93912721102680553042976115026018444437765405396181,769333011273159090528060334293143096834169803872259286,422945295763381454902159680806554168792719966979085413083913538775,579269233241488767738805763549350443968880986516135756469663354072,63078620613193718034291617994649736010442756517296797232581849,422945295763381454902159680823173819175418825885349431418813336794,7700026930321498783482863524737520229614691372116726435035,3464767862893620878558492105308884444150117844995163109430476636343516,510158041833998113968297057881936529838776193817212114063978187997,460792905114361932703647982405217961820423109037131481705746156766,467374923343646756872267859135447688358912545153931516933753588959,51629064424240900256611289163066214943450275539253982579838176,232516635302498650006742362740247693406183263958056937139964943388302799457505,7700026930321498783482863524737446484401608922016340954338,28383378332824542237151167326690359588406282446131460391085922662421777635,628634369961124949003454839026070959138200325225749584407866297572,3464767862893620878558492105308884444150117844994867961503304097877222,51629064424240900256611289162822786428632308197373368888904935,51629064424240900256611289162822786388737018208237075401854184,169108721888997171481273437512374874026702497049090548567510175042646775154992801674579177,28383378332824542237151167326556538765051321005593456041397107989221788906,28383378332824542237151167326690381366477765653626857487456491275801251051,4179214678704112549628289498168859941757400049309859306273988414328044,86178354999416703245207323072053581991447057868269374063365357,17364508000544514908907907718115276960555298971766143657052679589794997386522590399726,422945295763381454902159751621182216220108058049946881966503546097,769333011273159090528060334399540523459309018037538034,23192907448511744439916930167790692056383233902075903242534379943043686867892831407347,5675491718730973058232308835498449446821856583783730254573185356713204,510158041833998113968297057881941154247980120729396719176070581493,162184396074658677609023145083697908986,127611729563191437644693633708683578626,1361291652080036498548589014460705500318988,166173297392877715749373352952719232269,51629064424247842835436199314028866671351627062838732247715091,156864482245372813378133347904114806038,298638623057210979913846041,6302376028351369579196406875142130673225600057598653943076,3464767862893620878558492105308885774108518060129743721538650087804391,422945295763492217362800112365140763485747594755567204858099322346,730412125474487719631550083414974964159387706588057068,89161636372334344318027206968328911909324411817453,463012206260285328003912527822538497555805067677890798779123606830868218891882298513755423235211636629688439083421183]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 11735500885364382459742391020336009008265775564380702970783961615524738061932819156520779429798599795406273941845564694156669390150968680498061901706434058108612393542111209621077084259282953750290229238166575083575409114272442691537455343622729265730950400089064150384173792100812736176428828487808150587066007179413378366238769268954751365201587244848977007492954985696819612997524840808480755755806479197212958519190372537888511871701966156266848117022100387820321435373358910240069274237607146312779995182641917805777443944466998601469069609228434699194405761462225992444627826727311047080645418769418574654833263368695006694231356568718623155162107961557551580388065233249051047328671220714334723421168012586119200596117796793686392957191962689961313324582457185666298646373587820692679748375332235476156663305014085391373831736513263662480985293462746431312094647981980551371559547237855496000620467326462246768913174804320813364836445421756687116689901925037131117576019589878344781614595530176557512425225920493845186853716554560092753731891778720418400993656743602092948027490624720220884831618263070236063139866117421501224681091638146701926154860565721041978695078064551246199807517694534952311732450160326157341438565567202078656166537919407247795756218926656165205753661778967080093124496119685505179937751467933757176777451110781294836395602996633017735346610015924492775408516262430388523486772172280018690996534704906227010510515805346039622492757275775920557517485413847430606557962180210801974192425721163122649139468544081914916467037315833024844280645627678565017656481845051809937662726678024267800823093496033572406583921686328612227100655494461078351576074614936021387301066388835711081508006599502330084543974578159263174271379235114081457617171229566167054401967230159527311278914533733658129563502332487565258109211055653107946601548726026120954963386659440262214390890409096695620862748881681877284740972730147901356938021011157521361172446769767384995477425784003042982499040394007489340850206673443349072414092025972357001035649247730222572247854139670741198553332560668496472900931524873564515422613702884448459180596463564520815781943661723605730798928457431504668678500969217674768579929077590487578732946407637119357052922938818518411782045645668624245271712821892527926597557769642570884727921633728219005188911260937349630526587271234009005027066407410611476449717333425564664054430470044883908920064062646262662374184231953225426062924531672025217853521867198943992596848815841895322148916023745674771414706408735060686247193061475182382072753007325041835143991068355709340019364411136018029825689393654477887517708507705054809954320189209816667619347879535594076961475762630201339595542473383416809618472085090834241892514714778289442696874087907379334304805257308511496049233132854830572566690089046337130433255672791860061570950806274212376456878788934760918325006517976126916309311264521838566175841520201734407020106423980989388313430536230201061554874777949523481672467060866477347995391231482424201985583423089129518513143953828940632760791436357121015307328259803289426685230860308540227242202040597922128166049548314119981937899221076668855340910494265653049461066336)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [422945295763381454902159680823838108298190998200275798209319456348,51629064424240900524225692682711163979613223177684598502903392,1904776276398068950729466620705332430686472550222354650716874526074310604870176381,20446570575221150336921907344887425,3464767862893620878558492105270746230275969208326819805693995297394307,769333011273159090528060334369317967886442482583391931,2416735827411846400026222415551,769333011273159090528060334369317967886409497234558881,769333011273159090528060334369317967886440283560136621,93912721102680553042976115033102804886972103839667,769333011273333321746145211048671892731055665182592950,93912721102701821502214991583088731766337148211127,316485244110415954475494590412691479902192880132970343039238351607776686540232231212499060860399191164360152702701551,15300370420460368471209614140208317795463343698160827288061050960386332679623408898047]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 38889114859750021817948789794518205999662559431987076791971296041068255650810942956620260885044431604754686411555700262657440524055879294889979988959440957768963383980294493241545766030704765284026261512620220860082524034540745628580846988251801967070536873226583575576421459440552858639088748309447250201031375301882948337965161722147874165147040980185142635885845507970702161332933668150650664430785419363521214616383895612926665443426275584222203108303841213247254648491627849206309740669822487513352985691799555241072053030043164085610075204298037730797176722370360625467364586482652984585184830769379470329623682120631157113261010946466450603935178740486428631583438139079998420012513198769968020910331307815865921239394968900593687813413642151322894235326466289258961013477958637154779756764907462497677504305605523198724938305954294355440391245601812003473044435218276849616271462844651771360897016743552798720563931720226551982280391724805549597485641579379355605158763759664137516588159229175652139760990062397725170854859533348230959754090482989671670049894864631062035033296413138310572299878661130384079742906409446259192847237666513401230668569542175836666605622900319673353160557436861702226661125535406161205059641483979271588128006876618908683912594822833204450792362682183299705354025460957160054195574771769258044640120763827357650126732534451748794742258453292948277173478300577411670878849120279829371612878053400384624696048053601980280638448466051153839041489671542884376256018760747943652491078862749145398905955682664921583562970478206617498882814420495532305030310579143654809094383833918797601709040344386002224688445036202326061900778458313974619174271869115291592948301676412669275136201974258454628917891948507674539681498015108038142833957006029856675468974788952713653667042514097171803749662229120588675285502900271240336126920580026639674945243040619922010196646136984342292410148115722972959310098287250205963424333621227718355762976798080937770815382705660936478664851428409509271840268496761099336477357628363032790361641921162546621926090070040014251694876191592174148366854120970248707240047219013448028780274360029255893338706508240663959833730905785595368886476743864996603652113959657934259218010761723848684098830340527484105840409073247800857015149789989562416039206950910411867466271199382559956324516772888853333500126789705921196413769848542226232559816451325271113317837195334380875395244801299027718203492424268362899299168409461512318461520346127873185823925782507545548143334034218086047772694662829347896456997672882513416320772418674039665669873311256651124678654224515579832877909735474626074467929321336622448575445352514861655517362217963986376600633527909244036271431325160933163585336257323262201547496474803861726158895877799039377427232190414863016068893176431930524181379272494675616483137)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [28383378332824542384273741541784442100034474489603836670158071596305010778,11463955212729559697628920292126761051248054522,11151701203204131238094530465388331189246382367,11151701213840632710227341515405397072776548816,93912721102710463188009036658762578310819082064337,422945295763381454902159680821844266581812193781411324122905891282,11463955212729559697628920291262058927676641754,51629064424254420529462712627951808796493111783794288073036268,49821062920134668459852130806632424113260319586991327048290803,618758730950512048158132129253515568095075960443523528861226357241,18821509669713148901843248648926331708351581918095089374499284624767024728527634092543]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1953931189436320437286800627134629719856161836165035446518175970796145807158450882162551862475493528314822643735002560476937623826197547671375195378285112546595958735266285736973605783641968348496394119338960882146516557787670990350108578487729131324025422337361306025981559127027850051150397251086198985544009279223777139313017163964879513030673770973559582900280412430808802200349274059057231236476356131332640475485128360774455709980915660258275740384160762801953395504480658364238206831489168167374085443397611597126905080291394538970350954470824234781387828303691151727364675472114491485259937117598460525033239737239502664713208083194511823994304641042643802465407644800181372258393932337926287431013316027231476931562801755244617908002843852585499538079885847340790975668141065891746281207861646009395488254145677769595071714086530753934097606708291326508421868899109238455176539032663494592569956817843987425830058639766263111797112890147651570989122712249848817719638220481127457071663768299777839653254681253694225916148496457791720928276732073982028698512520900308734245783778989849882793617747531453857898222920926835032963505611857876386645370826126976937369795934330328364199425044175617140681715357037251604318702955327139708930723791080629303259186357122095688652691116858505684568651639854886581617329955125685646658929542649118430858713328881700380666240851348193394437702172875697178394309628072572679899857291678145999085167487566897068426061818549087322600326269659029183140738673034824926054533243963572598397639858294687983980327988866318628729030512339207178824186246681411570702547778949208049491472471849499357856406940192563520490090098140427156443795457456932369887713504677692374036665883668755328516638084919140288025186303504295945052249160268645320630387944638569096740407406011485973004919447127852963671193389402292820875744955202005447571187631883037639866713270750499709682593635801521062278139957759842159665769658367947969998485434600478030153259201365179470413093742577222277780410493924246037402767057104860036039229607665340546105421121351146508826122133222500335007651113754390916463135848576543652570387208759579993312943662444179273882353676288634367711550760395800607597646455036869665653705967949178702182275601659049876746541931013715003869159887473502931974916025940357380956007582160061974531494114168797570062989847164907689586301062809081962815078690170443282226849328777430918874765376096649083933542759296210708276358377425821074845252461954931927215040695395774898558266822179296452272668696257623589389109731946803765200077820986221481264294977173337479677590454407024430536630533294932799802452741082685202196608704672784413863060320563136533493310898978213451696387092427390176059135911822442773755575522686425138133534219627928800897336056405666908123510643343471067370147858219269673239266971429257202259066884)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1399408595303901330276967808991945452081944]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 281 s33 20992 (Replay.Compact.unpack 281 20992 535770117185584862144071662869016188837000723494036382870146613910016346917297696381563074250597599859669073852435664539787615532219206661598409582570944202883223534925609678879383140316388749678161175596538229826464634392411692199919121993888301176967103341222781231314186201487164335172269856114321414606487949028057104850659598789726165497756113126865643668937301126069634907998436283662093377642060391889117246273897726438775889124092218933950622791269574285553309118425245715779404504067050754595828593305330443505570155723594165923832527932903138254574796633319373990722871120718430740335432947211532120702067060865792191584733337789192786899815246464335789436104693512083804453704908980914499427754799822891963194606466905919717869488977247782865490951492480219635706718558050166823694585514672770359675750594753993291580599845262040698231884094396044765262318138355954852182289857142223949778853773453390461945844145603395017315540365301780876686136282652954777662790878161840658289853605949904436424893931057035434620279037780079916107516218636830756895894693981091476123168281763422841431740445844467352171529792808381592890201493113604195976949322698908961629522186141636571366574160587132915207259848455173752941986324009548262849902488427366643303832720118556873152581649448378414360935298685496265212294220401946339991401505633667266882792440550832800051215071863770046129548768117033068393567588759485273524732189306580658683858694837408389415248593741802803064654710087963965393323834972159102049469444)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238849453605001107216674786049153916592941704052991971807978495028640901758976 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21272
  rw [show get s34 21272 = 238849453605001107216674786049153916592941704052991971807978495028640901758976 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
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
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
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
  have bit9 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (238849453605001107216674786049153916592941704052991971807978495028640901758976 : Nat).testBit i → i=29 ∨ i=40 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=244 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238849453605001107216674786049153916592941704052991971807978495028640901758976 : Nat) < 2^k := lt_of_lt_of_le (show (238849453605001107216674786049153916592941704052991971807978495028640901758976 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238849453605001107216674786049153916592941704052991971807978495028640901758976 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=244 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
