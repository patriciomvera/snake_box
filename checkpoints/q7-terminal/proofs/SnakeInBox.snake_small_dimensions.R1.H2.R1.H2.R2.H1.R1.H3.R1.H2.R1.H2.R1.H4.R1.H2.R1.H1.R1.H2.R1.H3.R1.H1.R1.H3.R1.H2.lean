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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 11545476112387))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (leaf 1171471)))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417992841)) (.fork (leaf 97317584773263) (leaf 97317584773257))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46731190509573) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48930482233367)) (.fork (leaf 31337759301641) (leaf 48932092846103))) (.fork (.fork (leaf 48932092846101) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307817394327)) (.fork (leaf 88520954912905) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263818) (.fork (leaf 8043618171440365453450) (leaf 51129505521691)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 51129505521677) (leaf 51129237020685))) (.fork (.fork (leaf 51131384569877) (leaf 51131384569869)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 105014166282391) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)))) (.fork (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 54428443107331)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528357404677)))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103)))) (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (.fork (leaf 127005338427555) (leaf 8486322024707295297670)))))) (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222821) (leaf 128105521160357))) (.fork (.fork (leaf 128105521225897) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523)))) (.fork (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 26941055131661) (leaf 59926672416811)) (.fork (leaf 24741897609229) (leaf 59926403964941)))) (.fork (.fork (.fork (leaf 33538393350181) (leaf 59927477755949)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 130304812916909)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 105015240155303) (leaf 97318524477583))))) (.fork (.fork (.fork (.fork (leaf 105015240155279) (leaf 131403384971407)) (.fork (leaf 105015105872015) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695688721))) (.fork (.fork (leaf 62125695672337) (leaf 91882494649641645491159056)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 97318524493969)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133603213615283) (leaf 133602810945699))))) (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 103915996995749) (leaf 103916265447573)) (.fork (leaf 101716973625493) (leaf 103915996881045)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 31339772698647)) (.fork (leaf 65424767508519) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 66524279136281)) (.fork (leaf 94300641436780481642561560) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 9150449853405433495704))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 95509714830349899919687724) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 1564735) (leaf 34638576148527)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 7084410014100092207262)) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))))) (.fork (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 1613893)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 40136939708425))))) (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 53331750395921)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 63228026216531)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))) (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 1744981))) (.fork (.fork (leaf 51133264076883) (leaf 48933972369429)) (.fork (leaf 51133264076821) (leaf 51132995510293)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530389) (.fork (leaf 121510330785989) (leaf 117112149942421)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 1794139))))) (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 51132995575837)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 123709890978005) (leaf 139103322218715)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 1826911)) (.fork (leaf 53332690034775) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 9371954918371161129118)))) (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 70925010329693))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 8302034753247350751392))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 59930430971941)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 128108474179749)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808365639)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 61030076801099)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 132507057873125))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 8855504637150434525356))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361578709332299202606) (leaf 110621361574202983892762670)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 62129856716849))))) (.fork (.fork (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347121)))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 64329148571733)))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929)))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299993))))) (.fork (.fork (.fork (.fork (leaf 141303956299961) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 141303956054201))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857179) (leaf 140204578857147)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 141304224768237))) (.fork (.fork (leaf 141304224768221) (leaf 141304224768189)) (.fork (leaf 141304224653533) (leaf 141304224653501)))) (.fork (.fork (.fork (leaf 141304224522429) (leaf 139104127525053)) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358953199)) (.fork (leaf 141304358953183) (leaf 141304358887647))) (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926621089889) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3326217))) (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (leaf 3358995))) (.fork (.fork (leaf 3490067) (leaf 3227927)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3424537)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3293467) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3522845) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3457315) (.fork (leaf 3178789) (leaf 3309861)))))) (.fork (.fork (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3260711) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3375405)))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3506477))) (.fork (.fork (leaf 3522861) (leaf 3408175)) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3178801)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211569) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (leaf 3359035)))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3309885)) (.fork (leaf 3350935) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3408201) (leaf 3457353)) (.fork (leaf 3490121) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3375437)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391821) (leaf 3440973)) (.fork (leaf 3457357) (leaf 3244369))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3424599) (leaf 3490135))) (.fork (.fork (leaf 3539291) (leaf 3277149)) (.fork (leaf 3211615) (leaf 3244383))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457387)) (.fork (leaf 3539307) (.fork (leaf 3162479) (leaf 3211631)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3260783)) (.fork (leaf 3285391) (leaf 3342703))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3424627))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3416479) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 11275395112)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 11275427880) (leaf 12483387450))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 105562780467216) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 105563317338136)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 105563719991326) (.fork (leaf 139648580960286) (leaf 105564391079976)))))) (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 105564659515436)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 102266795671606) (leaf 105565330604086)) (.fork (leaf 139650191573046) (leaf 105565599039546)))) (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 139650862661696) (leaf 123159530176596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 15, 23] (by decide)),(m.upC 7 1 [3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 3, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.upC 13 0 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [27, 18, 10] (by decide))⟩,⟨(m.upC 26 0 [27, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.lowC 29 0 [28, 31, 25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 4 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 3 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 23 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 23 1 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 4 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 35 1 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 37 1 (by decide)),(m.bitC 37 2 (by decide))⟩,⟨(m.bitC 37 3 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 42 4 (by decide))⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.bitC 56 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,46181904453643,81366276542476,151735020720141,81367350284302,151736094461967,151738241945616,151742536912913,327691245096978,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,50583172648987,59379802542108,332092513292317,340888606314526,464033908625439,340889143185440,464034445496353,393666775060514,464035519238179,85771840229412,94567933251621,94568470122534,217713772433447,367281180872744,376077273894953,376077810765866,499223113076779,499224186818604,57720213550,62015180847,62015639600,62013018161,178140481753139,230917039886388,160547220000821,195734815412278,230919187501111,178140479787064,459649822396473,477242008440890,442056560644156,477244156055613,512428528144446,459649820430399,512430675628096,477242006474817,512426378563650,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,178141555494988,204530908565581,239715280654414,169343313154127,239718501879888,459650896138321,486040249208914,521224621297747,459650894303316,486039175204949,521223547293782,450852653797463,521227842523224,486039173369945,21745864795,25503961181,29798928479,21206896737,208931102888034,195736424386659,208930563919972,477245766996069,490440443531366,543217001664615,477245765029992,490439906529385,543218612277354,208932176760939,204533591281772,208931637792877,490441517404270,486042931925103,490440978436208,34536448719079703908465,244119770468466,230925091967091,244119233466484,244119231500405,512434434576502,525629111111799,543221297156216,512434432610425,525628574109818,525628572143739,244120844341372,244120307208317,244120305373310,525630184984703,521231599505536,525629646016641,516831405510786,31947657347,33021399172,31410196613,31409672326,31408623751,33021464712,31946543242,31945494667,33020809356,33020285069,33019236494,26577834127,26576785552,22281818257,67385397395,66311000212,66310475925,66309427350,67384742039,67384217752,67383169177,60941766810,60940718235,56645750940,302267762492004626020765853,266113224183966,266113223659679,257312835670176,279308438048929,266113761120418,266113760596131,266113759547556,279307900653733,279307900129446,279307899080871,261711418069160,261707123101865,560817778692266,547623101763755,547623101239468,560817241297069,560817240772782,279308974526639,279308974002352,279308972953777,270508584964274,270504289996979,560818852565172,556420268658869,556420268134582,556420267086007,560818314645688,560818313597113,552017925607610,552013630640315,379611858025047785011482813,3723878398533908715133967536319,2416744297419774144179768430784,295012731564574974149791938,295005647204103767823323333,251482546378130106297258183,311907879299243541086212297,23909610725211147210954,2416152780,4026765518,6174249167,10469216464,36780085458,38390698196,40538181846,44833149144,3490025690,4026896604,7248122078,11543089376,37853958370,38390829284,41612054758,45907022056,120960507810025,129757137703146,120959970414827,120959969890540,129756063437037,129756062912750,411265941475567,398071264547056,398071264022769,411265404080370,411265403556083,391704363136410020340699380,33650680691584670011637,31289353326164871090422,33650536567599693697271,394124871286943072905269496,33945864629959086248185,191337842970874,200133935993083,186939257491708,200134472863997,472847183614206,481643276636415,468448598135040,481643813507329,472846644646146,481642737668355,226526510551300,235322603573509,222127925072134,508035851194631,516831944216840,503637265715465,516831405248778,2525699939344351588937154498827,110874169612,2476177510334501902959153615117,2476177510334501902959958921486,37635807919851809476880,379619974628471217820340498,257527913381994995692802324,2079954478262363281442927644949,2079965361398734984301899256086,276870726549865660946780440,116241502489,3733723879634402301873123234075,310730390442951855835975965,111947911454,102821105951,110876397856,20203726429766389912307142815322406,295012141304800008190693671,114094936360,29856974723800339790458176694391081,461828554846805744978694443,473913975381508598435877164,2476177510334555939557612818733,494455678061052546466844975,2525699944067294602927847313712,23041778044314926414897535674814770,2367220645020199975997378335027,2416750342639204063090515775796,295012731600610359648588086,2060145022143449308805405741367,2476152119350389026202514690360,2476152119350389026210031046969,2139382855178826834701491671354,2476177510334592010144664064315,116241895740,102822875453,301056917940763964056211778,2416744296976998214624686018884,2060145021258005580073207730501,36750364204313750999368,461828554846805749273661770,295010370147117758516138316,20852832866560408377498278493196621,278084965896596592349352271,31288614639056880046417,102823137621,84567363927,116242747736,113023684953,110874038618,101210362203,2436538037502888989452999004508,2466271570988042016593917645149,1709784646780773366659653855012440492937567,113021522272,478750269027835068952154465,484784271504135513069195619,3723878398533872666537954611556,3819501137640591718,3070237586602510439716137668967,101211738473,2198811231504886504404969623915,162185370026511246986551563982979010924,113022505325,3783299521305122794240196153711,470287788290532664729211249,470277161668759962972721523,67797605706495997883648211980384342391,84567036281,3119739471842978618173023195514,3070244840157428127491185906043,2416744297419774144189433155964,85080896402656397139494066357909393792,105505788289,3723877189608053071708579172739,111948763524,301056475002715806500065670,3783299521305122734857978089866,2139382855178826834700954407307,284130628156466261864092044,25151445801896717317554086385226125,3525797111177821447951515521422,4169529558678970041954773569936,114095002001,102820974995,3080149578991026791500423827860,284125610047548079492993430,3723878399419406515654096589207,2357267556681259363553881133464,1881880445346907620353327534489,101211345306,1733320387077744279796490441116,34536232493505190302110,297430878405763610013012383,10304078169458791172989369094705568,1733320387077744297390018793889,302266581756288516842918306,3733781915305984538622387294627,75729922594317519256485578309858745209281148339661022053994935,24339961175909654795021939850645945,25475914766626949163754738743677371,101212262844,5397422868257550026249611619783533401472405953,3070237586602492414317411733956,23041728504950476403144989771960774,696982703330798953933988280747377105998283,25151356598886822673028006196384204,308312391481982579375968717,99062550990,2981114373781908800883807228367,2466273990020326947152628322768,70456386216624323759461067773664432596,23041728506159402222755218484400597,111946928598,115170382295,461828554846790351815905753,3367340786149004507199608328666,30992789678531565930422283925426651,116242420189,101210493406,479948568225676996370371040,479958604479581744309408226,70457359891139638563532955323616924133,115168023014,4248716608564269051576838656487,696982703006230821012279327862065770959336,24339961175909507221069350174233065,25475914766627096899847914417197546,461828407164757958756635119,3783299521304960605267365433841,5665004584725303022220133534258264211091231218,101209510387,114097164788,3733780710070000138491606798837,115168154102,3119720129029576518541408604664,195868859424670205243167225,2416686261896018090199500362234,3723877189608053071699988222459,101209379324,2416735828444972180940004823549,276870283918123871910334974,30506011840789780536651033703387647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6617485827814941071162886503410989804779025356851311906993301094333852004265356949770896020833581894572537578803379708970766943676331803509251093106151091062577688491078938405873513360231843666766206414913469880542675931129060027992427104236961908844515263183620165052360228646942489427447773728016086573246475062085122260969840663131874709940898684432089425898905723503202710509720903381829163680513406130051472537399453622323009876572374979801447933433853297973633307190539001714645621040752283091511348702955511596936954598019329693419489306775671701799865517786722742930794071545379940064705002480612666385311296139020023678113537209305459970234428616442248474180289942772257606329183028483477680368494357645092481836366842969966958358176858026804631236697010805576449383110229706035586626344657736367154729711543860138306074695733973501641355744315736373326472459553476920738484334610882650078097635098345627874866631667536366181666534715906698550083547096356436909865593418517865715233514725703497867980756688416165478573461925175587844651741804059782364210164057470821967232897808884595871554699527205344117024321600847187004290087210516790827079955535446416268655934131008216227672983577022669997992176571607769296678043605045392287996933635571503791404787688634100072596971000952137544934195717124713618859053794128367154065991663041715136781951955790533297789121688506249135626352436896641217882110945596142590036980773953365351172221399916402586508624012465360931625524225656504168869610838160240269751729597589055687286396536239733764019107026818337397236262527785016655495632886406040113625281559655013278485548295337680667943241026831368360413866196361784203022244640607691248899243003675891410260474296857880096924685903732509637392048374006696060505013763602475295196241282281073777971063151759277384402028578251696393554341799132398899986177509683752634049468767978053670500306125881033863214005818227697361368561213067791415896774767243932865577953000671903907401891942697846578711826261767262689522495619705219098474969138709753346207301677312488940072269820303986484382614110999769790678435341517473029560601579608542429870054489234784914677583458018040682426400681291487241801309973761484189206734700680755080022729319085387614293065832611605627212548337634468022437092660756231940230244022616256280667720240483261082101723914438009145586283450719737857912992691509864932891441486722905943298872968235963174916507656824775150362977934398038707699716410604232605913701521253294394849145200184761800570529112109837872275696515540289910723425599626876997404073893605220763660337665640522122939307785344651386006697373734760889087483529237545338308440205212906382131778570675122196264391310405926912876310074046816978684969514021701810891745040140743813493270372765884132272854342553024223498076781581632143815637185480009382971987200335405809246677779541991727755498495379215660234496106539983300508059296729271959329467176619713563098312891249657764509467811495976615635880406568298293452889129945982952154414156683135499413941922525451592117070791762296224114069787877536084416081689075321453559760928795509417776062879637429176444870163602593626324841255835588714685333999894705920816924199065164168822541832681734396555641522312473191788905449146079343884040000944354598865577427665345826017830983034009434968882321560444629261359511973703698037732088262044684501012311363259803243436154486528296287796554854305061509987044070341373075522672047282757075255878619759342564206333583412802953255942319611423403730050834369237242579641811254143445243394070431659704731362610025905735133423638055739381431855316855388673775705077480484687482080911678639688270377675449649633089105480450433895094698407335336433823040354206408758463138458299982316473545679758603160071218422834242272460433155241199001494016249375131189048132511043316363548210626140795207210274042456555988881707152991903817695799425669285978387882867294124546373211837052443193009071748799672517793747033582857445764588269405452521831922675740171805971510938140522409901132097667334397806292350814903348120338181338228986930631410767856167093543392229044479621652475808259301441031314525387239294830945258365942474262307926360589029351220170484059950805665531920067640550694079591284133616292234893990910065958840264179248971465114539688015779918426144770)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533908688737902825984,116242878977,25475914766626949163759140548284930,3733780710070000138483015848451,3080101211478870072072065389060,84566512134,3783299521305122734856098255368,28558900509164714133691705498046986,3783299521305122776637540635149,3783299521305122741453168022030,115169989135,3733773447659456241663342318096,25475914764209097614608468057952786,2416744296976998106867177787923,37635645825446913348120,375985080566203897487364635,3367345621852282965716307153436,301058540497565136473854497,2466271570988042082564615311909,31289353326164871647782,32027223089113253712423,3109780340941191465814249509416,22717170333585490824875045145940521,111947452970,162184964378319173067663356096038965803,374776154674522877107835437,127895220370994013727906730510039206600894300590641,257527470516024240295744050,2476177510334501825987165655603,3723878398533818651929728487990,114094019127,113020539448,302259497341767517918794297,241814238730091270764696122,109799772731,2080014525801965717620751525415156205392446,2505885651211399886140498809407,461828554846790343225610816,30506011840789780320504639868670529,2416716485041508486718147039810,4169536812676645655884194386500,29856974723799011120428926998319686,37339633152170875228744,24583548243775866126092999677252175,20852832872608580061195873502106192,19148902413385763214680613261283921,295005647150053973879329362,116241764947,295005647150034184015811156,23041728506159402222755220095013461,2505892906980683546664807862870,2505885652983098064117668385367,1328621887211119427156409920999575716368987,111949288028,2416735834053304849681847063135,1328619227943772039965092543113991909184098,374784861591768861665694308,3624823851101936661010415194725,2416744297419774097997057659495,374784271350003903954096745,1128479496345554286223079616715050043913332493350736499,3733733552221550857218802979444,489630011036498777707057782,3783299521305122770042350178937,70456386216624325530816945786311742077,232141207274246138462376574,454574999821002989960434304,29856974723800339718409370964759169,379620269776376397172642434,25475786020863011220288324153807491,116241961604,232140618113349487755760261,28337117550869238256263,4576057476125528713,295011108088938300936131210,29856974733472189105270564448539275,127895220419994674564521869248765150071068923040396,696982702356688631741398027796764844823183,92451130262398102425998433911483164395489767035539,166172485690399667443894345174160052886,2270441056083287990353557031297974744519323,288967363785980987213877917,3654553752791684163433583874724,23041728536384761322409794609124005,23909772878986988360358,32321614270791040504488,232139437269527187454071465,34805526075068445249034395517850282,307094610216265481500693165,224887063195659512342090414,3109852876342722328979213030064,3793203037191682791817545257651,470287197922664710911759029,276872350151616307126080185,31289136979638443053754,696978715322154376894088127588318923494076,33060384698677232177854,232141208409159846461412033,374785156793719442012574403,3783299521305122770040470344388,2466254643221995685269370573509,2515764992124333326563903804103,2515764992124405384157941732040,2515784337298990773607721865929,2515784337298990690040006316746,2515783127635229254868411617995,2377133843235266664079709704908,301058983453634264909746893,308312538371322039957983950,278084522940520851268702927,2377115705658155273135950140112,2466258271770738362762127217361,2515764992124405432545580159698,2278072040624667082946726859475,2387030107042468368978693591766,253900693057175954452615895,2466254643222374073399976661721,32174472690159777059546,30108185147923100734171,32173968282603196322524,32174472685761461818077,27451601799733551108830,34535655966782998516447,33945288098829181194976,34535439789602838221537,27451890065298370400994,34535655962384952005347,31584104809011551474404,25385530408289024742117,30107896891158669955814,30108185147923906335463,31584104822205691007720,295009336624982708357534441,2416744296976998188239629357802,360275537912893099765469931,340930363831959589640278764,442485446296811935570006765,360275538129070279925764846,442483380261475680100225775,336094069753274360757031664,319167042423477278177628913,319167042423459685991584498,442485446314837329195766515,355439244338615427194229492,423142632894712303955415797,423138205676134613663027958,165508926912646266161367912363954541303,272040779628476411782599416,253902021312832249476518649,406213243949297436000260858,162185370026511245363111953920644092676,3070244848864345375677988147973,1257819624170995367112986006278,3723878398533872686328894493447,3723878398533908730530352501512,454574852247050402700890890,493256788495342665231176459,4119990192014934616617689289484,493257378863210619048629005,4159609109565641063085958894350,4080380947051376725492414944015,4278468278593876283036271448848,4278468280955347790035913347857,4090253029095270880087980479251,4090272371908672979719595070229,4090296556919147956344774660887,4209114615680069486109910995737,4209121874843481996410426233627,4209126711137056274081923863325,4209143638755366494641562391327,115167761184,115168219937,4248709354123799555275068379939,4248735956100614165207198208805,4248752881947676631531862561575,4129898548622791936488379913001,113023030058,4169524719433412293938318611244,104430277421,104433423150,475112864947218479671546672,475123491568991181428036402,106578023219,106578547508,106579530549,107652289334,107654648631,484794307758040261008233273,484794898125908214825685819,108725637948,108727866173,489619974782594029768020799,109799248704,109798789953,109799904066,282920816586847326348251971,282920816586847324200768324,282920816586847320442671941,282920816586847328495735622,282920816586847322590155591,282920816586847330643219272,2317687329479453365614562579273,34536232493511633539914,30255578934535570723659,34682797512225863111500,4863988760683451215,4863988756925354834,28337333750042583896917,28337333719256258319192,295010370147117766032331609,423138205676125801732084570,1267804147680352996499180032860,3723869934872273547237672063838,2505892906980683546669371757407,2505892906980683557664488035168,2505885652097600298778958631777,19797969280834683930489893802906477,2416677798529620899475105157999,295012731564541987458782066,20528215254729396199942705587065716,19797969280834683930549271726265205,380172022235706837876960167033030918180459823830799274,51629088944183074918902329132315956449950528641290193057354676,1904778086644096694927932963083877749762754272923090248120973370157088869947708385,6302379021506723012561319230651899119622991806968911107049,3033309974294023711162912760094283079266899743950619570504244369593343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1267283194941478370527034899293166519343248376613630035216834273704144197264882278891802098743314219311719658856980211815975461264906812414287301925693374148304849595690728596146804197341249136695066418271974153817394808059224375482608396724460046265043559359275779044464649387209965734734557902890065204644364369906738672159091481228401395063749311331482136829367880448670226484986904777318298234980671682653052679743908523239566992071678718376966742512506993291571818147408871859858004058443889658213488121800491890763978686442780500393576284132667191076754285773111986365087204643256215266079799179848651226775684218720724014908405605332522744244762337042757256256955379782007547968011224313726801054662522322376357356989281585373397998129512327113992547251761411186050347566691714830537119139437132490121190377627327808813150930162431862185553252259544051421131646927662168056949080076796641663776287509479211874806326764678770564825625512348887512017713085798340753124787386401434354266752191180731134995535295787831867673054822472830340779378197778147297727088946874773638792886866440327206617699383408936043740172596672442596828989335485318791672898460586767476211949000544038174217676645485316024144776588729153395636632420199617752937721442858049548736228407713583818392755826717844546956280275478076156455660203702088813808045393350012547803867553775173255777703283043075859530042701688327697962473613580245055488276716419202391288005345906772444542428791324246343586238894939541118380423163511590040752093239948578959518526328437325124668391177010565717505887499866489537409110639321524951455929391497003121924452145062601160489075716284708701455703695423651398829091496444336146075980801949571972350811837014953071165676137832293499786716960409004650886750139368340097417622560808221229644012796240040553428250788960145127504555117567639031804250314299346066528946378723814519629884669942240638376872995991791674950638031066760929232703467035718677832261137759853419774765752588904903449771585703300539309216586427369906703002293293141951366629424534747935892357546736017854923965329578766495161412012635271823195881604791050533567770719238898163209415657549828697069885682761577898853700821830453840536988417369500932393931415017932837028577881314105763140312117653361005748663239851121046232567863180765199056215066726580951865130121825352269144927171615019467876715813544508668180971130602209802721563430472401776476166151021811445502958109748884373518062703202333799183184558743370065450919993059009899689121677915340001168080343051287377914252469951189822444423631476620038086123097317332012447723774569348964649908437696435737984918372445952228849393879876178722161727190107362054860631970947733439186902227679711799517331791545536717421951701837569895538955983891763967059674283565018773706950893495862567250197420434149948383082626069059159335145465447421669886789581823806689921223415229934321111989218373750153823673253252815529486369403929933059605316962258509991489048832740964062665492284443091933456272720074395402902268576838438373387872431918839806050970610367096730752429538929725547615912733420459081767471554066676798725355696535440245881705576782572920775880551075365352412396197296089409170894263155325300647986912107854556161969770891126127605567733187429029754136028965712156493953997455449259220344325606660748191487970185271684068363534474700548937123183632407092671752572049040398993248588341885299961074136434793095409898387145088569438870332925386039955270499055124106361835911306346315051343046536321486385369326210977991946611584586931298144952572055923661646048120421072989949537734688480097237938760637778160221786729732334208919582119418260534349785753008764327051900)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [494465713594297782285440043,757359657325266057805625803674251582063621052355843143,20528027078161834563482740957779023,422945496630747750102495182323904762012649998072899097135419495518,24795342688717003560032,2505885652983044014309769352360,2416750342639167961710428558506,2505885652983043948339071685803,443690829170483356947780826,295012731618624756815860955,3733767407458171298334319973600,232516856279796959830069908844471698669084633207731527246232357471099659654370,3723878398533530386369204688104,3070237586602510439716138194154,232140618563834795087664388,232516966707738508479090534752483010550365100076017908134211207962967376041383,2416744297419774115597834655144,232516966707738507675253575990860674906857408672632935563055922677817608672757,230707163079328009501203740249905697221819935864135383429942833563867382683135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14661883986761573567984945991463322035506956679457619849771146192093341916117282099607472263053751831082679400434795953082111375762925832600983959667463600560606257291143924075493304604137506412487214451198494284067303830305639301518863991874833199081894731815130967372322416166036561918110352069747343564980579238078546761999348406809895036379056755302770958256941926634974269853031021590737686066021274630840637840458057672856696489071038599812118523019446255598991915032974933449736736840526963229809091511815820612066606020281472748536429823130469813288455193202287876866248404539163400385085925003162886241324889266797330309252584897739484934608395106970151494953307457116677938586784595435603186766719274133300049460314593508135395984187630585565607756387226972368893259537911950781070792035597567074886308264143282040824882755813308269182864070041942780950504993297513459238285498755830411215604961864509973762014282228701937115635187350551410901081766070400083788076404503501221523735138645592983840574722523341602917660498603810131107116088649656838385301767409657782545812285903052619863834112430228483091339358230380701765201206185504021083855937192619372633663685017239936148814055082953204591787798313876999749907573503365856505216126631437790263157117697234330915335082465166977877735889551859279642475687448461271893239700967361760899815089614279731298530417676057842933728487124815341177038055534182765225107144851938668557520444713469515312768452480524249157109366377588947019948392087630004702254954051059052699724994323430852059148403133231546583882197281183359262610680398452694383832718885351629128577219825263386453427853892571084733533663254763658494542259257866208998292829921087307982526536101430637044551189955719886965914481025263271257078221661630113590999128245571729411117504533643994232512753732695166268025812568220704688232204319851977706931137395403990963912470610146958798262571696751324743339698800732192956065316821445792879400419043076120090010852832240170904032525686991263439219360296026158127928970640398442034739696967377430680767029098801467861288019428602879179049295115052560119182882164207602862334958305076636059473193106807127071250292383775202624522422232875039573244021813553704427597308707588504440731078128436515686241541331280228562881635074588616948794636013170246015584086191506038512674721225334505116999420471657106591488458355507602986459377819700820987354727712588834048222769332272009820896233626295949591839212669003581811979172052915018082135285054662706022592827876408784733986165042829349834020729206442671746821253276263360217030868003940275157454816596109196662426218054018952356696390482600294697419632588406854441706091357877313396459652520181017572232116441464084012984884220219424734898090625848243998224549076642274167435343475570379370743795923301985890774910682465271680765)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [302264663006639271734515245,11285538362109143461597141378056600893303821951,1904778086644096694927932987630760880544431490622610616033261428764744597448431299,2476148492572930182314990343878,2416735833167861145145346496218,2525695107773648276458404779817,3464769509202922425818269225381462391863719272829564611311514478876620,2476144861072528324441068771278,162184964378319168934655794120283396050,34240472021809630517204,37488252071820866033622,2317670402747001198388252252119,34240327906621554661337,2525699944067294602927847086042,249913038346299138246847887147439757277,302267467019820483630143457,4169536812676645629494037223394,26861594155954623846372,1377629194593401295419422526826369738512360,696973397598874853089400212283006481111018,763345239154424281661531367592347158537666518008731628,664272391165903886098524722651838063974382,6204272363010845256727436036398731225380230537689769711606,3070244848421623515705372252152,85080896313483610685307660605618067450,2416739461273719753907621894141,696978715322273227600782983254887592302591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1057822394413695361447770556547077287860724282619204356392042070562104108365802651502685837600083756946954729019149519355191479810586263603913523994507042955650033899427508807185931025192029143200569413211495644117241067617947776166954567584217830377601807700434242873909533832515799801647287271157521906042786911890487958981282827703150658847016358747135731173729049144244277931207864188405868385781761813182673399987352216332369569063357001516989020332802000188264876303980510616968877553249423865623612066240893385779952519211600102826467094465598535078387881280889079134135572468021767749577087013194774084698702705281433400923003972559913787242986679551614476720341778912657375528670621555285269179028859597729614086655532542162325248699310639786941077483297376713210240020474074838581733471272617550038455957267136038300524622478852630060505796399520215105210488622056357784512181469323666370491544820243879360879753586776260866998218892745323372351676742317125774771901142518061043836991515638001322472563892468325397931712061172098046308764759169056121880157630105962875877342604425517656731537212500969664259857834780147841094809321904038592244796709851995099777149582404480404374048852167637438709631225886696552284311047832821654141529043011426245422527748466397493711850427299043600445786709645252867694597833108338698678631073260914668081611134402132605400538066640035920028772719984055741668664968642105329199153160683313204795778823403449974250764264423398423141920765130932051931613948641238919044822132842482263726076767623634570801245897141727463130194783274277826426562226680462233107097573129209415752902631970260848952563302286618217860177303786335256370089711897747885740396225119809971257986542260310906215339071897383728264863294891835852205802728786400673334939766733313861721110427178815511566255796965162593692697529588838318745789265639715167348603870269307141591682639062699071177007948146776368935460237113053632093622331038557114575920711424488173320360502583639324257128972116042436622466653524674519448270178351462075173626941572601913650486245229735599068816167398934533660239026510787896135329489679923740711275566430740244582260474525562039335932350548609947908251172048139558485842759901563601359224774553485331813065246411724534555344753910528500955344746206072749399641484652017275117323673035071681552413951876155449593308760095963981920693401310564833530044211913394732711353782631969624161433265865428862848240014751883167889512455663959197788643702800740488668473256686413544122823370479990000786990803306402968444953080335085638899086922090696411906538681463547403708540172213829163005777614559076294772280261413533910767653407537309062084119107610067246192412293898725193004299178104422315520214749191477994300406078689756353111694941539790378908648567645930367262024268150186174169373161727700420622260345448208063155556845720)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [27156778182317086840833,147559886304580502796296180902645471234,478748793378407555699513347,2060145022143431263619228375046,156867889997223168684656616128699701267,1049896470536797712518548264999,2476164203885642158507327035432,2476109802223759500195002423434,3723878398533314149815147075724,264782796933714012697237646,166172485977601756558102564550025910418,308303831273901288814614675,34978161647371867461780,2416739461273719729718365952149,2238410805652363463629657446550,2416739461273467446775104444567,295012731564508993519982744,424343588729932424191023258,3109912123005168592740819736731,168167139366744417872717216803927005345,85080896313483610685307660605617281189,85080896313483610685307660606423373999,411048357058066173695498417,308312391481967185406957894,166172485670591416561234960056685762889,10081102089498557185378438078499934931316119883,218840368692951995351570765,297428516934256593191147855,6302379021507124447752964346056989082586348720316667042128,85080896402689045958799755536240187732,25232525848965277569521101042522454,2387020430027524740010880538967,2416745504574418062178744146264,2416730997464582686614689028441,29856974723800044570495395517995354,392916535835196397548018011,3921925832277013384419533461854,27585225980556892053241344731945311,10304672454428764718536550725425504,1377619889186025468462363982244016740637028,3109858921414632362678089488741,2337514919485481402737951381862,365107256982870868519885160,2307797108824925572868450818412,696982703249649489134464017534816590240110,303476393019612087006140783,89162127075859609224917113074775879563076245133685,291386101679666081696848247,295012731672674566862412152,29856974723800044570495395249559929,2416724951802412882353000192378,19797969280834683930478898686630267,295010370201160965587343740,2416735833905839001066553907582,1328615238961551985241418645183443440245119,297428516934256610371115392,144902403888464179111295630985744357761,15578742729772703643040896451090820,298640689741153570307316101,295012731618624760842426758,1252380688629317647415782936513765103901064,2357267556533577324573147830665,295010370201167567220513162,158197361104602996403881832455363664272,295012731564471610122738065,295010370129103360006691219,25151356650877569018342764038396308,28042438110221288937878,272040040677724198036314519,14929656121781454110424799922887066,3733781917667420008022474758556,10884048717309547152757962546126934284653566365,295009779833293012843764126,67797605706495997293460516603259197856,206045917742718942024021449646495734177,2416720116099134423836301367714,2297859734160186512993977932195,461828554846816746537982373,46773449817457150202080254881390281552818077964710,155534929721124678267786860399553812903,380830377250577804051323305,2287990063768852693607158782379,4209143638755366494642367699372,34481304692310739782954165007096237,29856964820279730287453196325001647,280496766211043776005380529,36602375944750834129331,2505892906980791652855664482740,85080896125315515197526168269056842170,4143813095423580603,20284687688992545070144558971296188,273244834714925284021344701,2466271570988150175552741972414,1377629194593401295419422310638198220528064,2080011867345974132072969990744461946952130,80427868191265314913304215336900893127,305892768649057679571950025,257529537037775644066322891,1355849129268398212393925739957937076443600,3070244848864273304883368335825,10304672454430092956116870290119122,10323273131373531958878941419881065943535282471914682128857,2278081712621519810338830162394,5620305079047159135321445132250311042361596384,23203690676168195185877944975694306,74445774203715787254945616538280204771,25475914804104092455817591959493094,6302379021507124447752964346056995127215446793462540573159,23909772878988867475944,2387033729982806295956517427690,658865096222845462188230499495441822292459,696982703330798934589699265315005591984620,374785156793719442013100526,274454203490631046900324848,24339485792427016597706669793253874,20284568800803837126079475362961909,30506011840789780536712614946052598,30506011840789780536712617361971703,9817280530721006149050889617054200,577178715886279451109385750502753301633530,19797493857452180447155474391046654,3119763660248158914107237439999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21910739775182432952085623081299295081789534394922725430236969901056068846259698461978158116394573756453872689852477758222300069761547729946905451360382543848134328679533097518676968903810547004780517805808904023692408376343910000865844674822048181554422306415020353643802903882584913554131504250770080946612175569611442149666029320319587202706389038534886598634803151847542576844340565875209652150585594438411707394679270845290311766707118621515613554297382214511091098986874380646825262676408271747251346709744668654404391184290049733337044232520545463507533097458215114178813815906393217441373229713059911572148360669872887468732982540514984927273041646565467890208476858492362769490639856228292595776693963108241163602411388040649595980616853125705666826053469089884684724022430764692790845694045647207312841945689054173392500957183505113961731466481603602050520030540071785834712352259551048872753482255588241792558507956839688763494739589880036363723744109040247752809683572766976986589120164921972096906722982299473073216521423508470352315658286656938136487708729339184315377434934088429300660973921088057752279951510429035759756615161251246598390093795766197516913737390069434125299951714834928717994320484474789370147049799403375932204456885574348669249978101831508525870553828467597141797532829657080605720120988722771953905931648894268866705264294900560994962633211061967536758752641425021320764932141298594199773762540440080101603402305830250957547292338582475160195176533629354158008635001520561899278726628738980921579303502457597109170593039652615284407154688538217087563061898843180063557121794301939609616885920437086183927068533259706246898556803112884109262199370800020916478645657761793464081946114408469563135178967744780311795533336730835180808819430908033160480903088489622625493172860119923284205231192262439070165709822411462914025358958285677290204689758466209161931358659222726565222503910433378351424548700569400218867971276521182216527871853348567792365307352328110341552917679532564703999809946999482937873413967582184157116327364668783423998450019318395589118120477796135337382162136519774056228777522061788804153812091526087396739592415101240812660370731216968618329516939555038421299597191788308501095082995802936089573214924941646003831042785299580773745020475540096013372489058658181147509209234322516451372449164103044899949785069284566777377146191531110315112237333827228140881193455050925509336798339680203243796329092569296820464696821664937417993855250286120688923985306588556532224138392149511301828773597602290361974479544568981474573145820462981206366978384992315889428881883002382752424112597516397364809230825486656636875549039065673391381949660609185374741539232518929317100119126360141699940637659728912495750659716391073825024102555929548842143020583250654578581395105673427970134922021104647957201857286771239103830118530196056581574117150536638696684396422376191351707395841715463788519091763709142011938418073876921966369880421977347204262152752705215079322164839290682653821325983708031174380945381423269044463095631846364430839460079594563769045979180174120959174619564628842188289200143553363691345862950587436278274091095726340024663650047628507720272720390992010018315422375240139283251881181701213045321472975546516500390696559336733257792015285974610257773111905865306676165438513984482187862096918587901682)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32617194543530491058694,2515764992124333326563098499591,3070233959825051595825124317704,295005647150023188899535375,20852822935234505527828168246827537,262368634679266714182949398,116986019511631773278714811225905175064,23041778062448813709110373809429017,232139585672315835429427738,1546370692859918862853756888927043240729117,305893211515041631793322532,2003805897119490486601946643012169627081255,307102579966384845933779502,2466258269556732706572237543984,1355847134777367402312426716033638109026867,302267762492004611255802420,3070166259093691409269766527544,374785747035484401603123769,295005647204103770776640058,295010370201167567222086203,74445774203715786664649797383481399871,2505882017350193135371082406465,301058540515579529613908546,550804898609266247932789832295062168526313796029454921,2416730997464582618444968106570,3723878398533872664338930375244,34805427028982903952681496392342093,67797524626382444011397843746247809615,3367337155682124784364033808977,2505882025615091126907235736147,3070196483124643542324197759573,27585225986601521151314490605312598,1328614575402279006254626475759527662721623,478752777568851908727478873,281709381649664939238496859,33507511276721658901699567054592604,1260165177169609706096111527340017896493736958324054623,3644650234838800546445638769249,10304058361208794047365393947499109,2268149173217337386396398393958,243021246520722781740604008,25475914801685945668672159140977260,22717170333585490806856248589949553,3723878398533818590357076351605,2416744297419774045223185062525,295011697808224143180667518,2416735828444972180931950582399,273244834714931881091111552,307095494705136548119059077,305893211316826068484102791,168167626293139807307389284594804071048,32616690140372225661578,5709682301696517132684382637595283649372756624,35422018535405181606546,281713661888850952840026773,29518339688731844582038,51652612997558112590487,37635645810052944599704,305894244640820347361172121,2545486433547042891818590018203,295009336624976106724367005,305894244658814945802754718,1901671767873459075158502283935,442483380261466868974721696,308308554216915279507200673,454574999820961199659195042,302264220284781502705277603,295004614078322860752018084,264782501767774642820324005,291384329711228145885452969,454574999820965605759785642,3109852876490368361153159928491,20528215254729543197353175878376108,4209143639198070324804252408493,3723869935610413561351290264238,1109328479248702872074074790576,4248756508725117450018513263281,3723878398533908750318340184754,4090256657200985369275139726004,8600633083084024112648552952437429,10385792168770284481460194453002935,20284578701906152033814639065143992,10304672454430092956103678298135225,9087618921352024811390322480585402,85080896363065285472934564519535352507,80427868161551126159978609706995718844,85080409565416877166995646704291879613,253907698650631607918955630976775789246,166173297363152648434486575964558793408,70456386216586847059251190246918003393,249922448552422045979533735536020298434,15612209517943605191394862202922440310777486019,15612209523925131172426983630989572082039036612,128617809089700860333219428829049656055407378111177,124232813523199499542396869181042300533244967459530,1017711554404873293105251045721857102048736365873601227,9244375313765968602896380110397918853172734368122965007052,305892915610443749014706893,303477131033490219975056078,37339633152170874706641,211586961295173613380836050,276871612173775768615230164,20528215209993975317429251595049688,19797493857452180447151076344535772,1328614575483398741148918586147556951071455,2505877188731221047675273091809,10884048715314325628384766451984207245547150050,305886274782577214113618663,15578742745490510257565925365521129,3109858921414614328486222699264,10304078168249422613473980783991555,2080014525801965732132583763304575209904905,3109912123743038353487761840950,1128483882054815427291976250097356114758292156196821834,769333375801140105709626394117745026453734932926438329,3070244840157428127491186432954,37340497948865331534780,305895277099960736231201726,2515784337299044816803250314175,212796772756690750714387393,430393531643407235837729731,1862074615858022673997233527749,305894244640800547561446343,19797890041790804217986280237177802,290170534041230236980911053,1065605694123323202886403400936096342299163153603369937,374785747035486605189782483,10385851610443466391306522017340375,295010370147117765495495640,461828554846755158048349146,1328615239042711351141929650579851876244445,1822466577016127052733388954590,144236816255699510408233278015553936353,2525695107773648283055474547682,2525695110135119790055116446691,3783299521305050719057461844965,37340209683300512242663,1842265156787323341012868406248,718439137972325438336346122180994834629838470551444459,1306833179064279535551787825961109169380334,11463802742968662845661069077461715848364301295,93911472070391310014564428072257812920842701511666,232139437521728770345245683,379621450331966117467986932,2505885644570463909020183927797,1355847134777387254089951940153198919031798,295005647258153567937764343,2047307549526969251736977843374402010094584,299841940742280050640722937,206050461398655715811387715161016572923,11330085400680870184959058022634156154721147900,34481364113432920647118142201961470,1230603282409491843918266367004386586008575]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 91366173990250477292528926606717504567232856896256673589981389802652960907008109324204352391543196581665290529368045108549037174766768035851292246996579184186086864506676794086585293377739450459914287333744697322441883507097123369985963866962933848377633168950556743647217054839184212619789602734151560198116340192528479198683507960200645802923084580064860688422291133957816768229227733672971238776328909245010661915024382180344331282814619160806750190528366806861958795028260467706644631155002683258951640868778203871844011741788359475423688949051510854442478515338728757055593790715151428164392776821050807851572778118920977037171783436039327581349602353159662992289559798699985142978980812361212501275048532886601825789602937190668418557323156274453648708850568524600067406378352666925650114891059105286031319611523278862798832684127540565906495746394601559462040737386615673267598953465249600203025565673434329532263594553987807367620156224469741203039145945639460570148423201527851850694810875444697066803874275013729623074040277558455313093214535598210939598403806717622439908342230088755422191893303016386434299124478326864724926445093268700966925599697456685696506928638046659485095474465705830954779492006379209521455547370008718195429940835265132184128220628788758088461840547767636074010029564492785245148309854320389720976891316565192561268213397821278317703623558571934718400393628853998985146494153578317234415438977636306795952119241245624390397668787017077732274819519760540071816534614025943810451141464178476496120771688411259274908692595247446922252309259748907550616781713670034665353001955600171119102876989640086674177212863582761405382917525311338477134364934876304466188927491847506225572239598779592893171207571172371466636390844427442630637172559571648170006380944370880443706229598201561808209770693650556250451398312720769420344443547740210625360384204587824082455179815365084428147759305443968861833259421830082057294618913411208252884474501991681745205074439846414537878846398841883358314285862820535799579296505680642416577791388174832269504379823555732708883887177022378389756046165471819727226867520314619455294926896065334675870873051943902954253200149087944966621959549253164200314738797084225100979283130934815085078420187022140753227157702862595244819027625022747914399469966195736250719099336401968841047053730995964856366931250503360367597698775748136684117771208289478495743672705541824671962904122319126107341461664942480082377217216982409916406391734639383305253832932911939877337366936771812530725543175884914339294943031141164997400839442717125058510534289087304905659878842756079987097447369486975136449133735259761921640590774099040497677388895392065810478459477365596518736323571270079645406123062320636471468909125972173747170998346360650428115318682674839107975526270344511022463274196242194942036819435798587790869503060748276912946924078145425531558792554963464146295484724438667366285718270510836114531229616374391143696664948978741777886457742369867533842244279757439928708113491229389737859367184465151588303741125762067288695915684480533834450735857057631508508082610509095623068750726877812877240974864137316148297828832959720649590743358664043057611945617826212618533890685582212503918790298818213082595534308822294247679880998687486247193391673834178491557426463963618416302047040289269851697641031857631705276985605699388156352461428980146334706214425601404727906230270847338531242338651517659804991755800239752805189805722612575559033911502304779997424956953840039020002442639817890187515662026)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2416750342639168027692938599425,2416686261453242200228716780548,90989450219096306017752482955785103292149744540681,473913974660849086315437066,92451130262397437812000522110143248782348364913676,1355848464654430051051770826274790396926989,85080896313483610685433767993596615694,85080896155026076140375294866635922448,696982703330798950301011905231397888138258,9087618916508056544830887241522195,305885831898583260891946004,2416716485631804297076852038677,2416735827854622320786284354585,162184639830051325739460424228714716186,8276074915343749957855447611546652,212796772756637965832395805,2505894110002878450161994767391,2080055731869835063319260601358853244460064,28558900518836120726630940724337698,168167139485596337773379436253798210595,1377629194593401302673419950183742298004516,23285474029140240649479316111662120,11285505689684439071719664611507734410438908975,4090275999424091667344141687857,222465965398034580274715700,29856974723799454220641849069542454,3109815400085126236027799641144,10304058361208794047365393947597881,8564063334952213800136677870360157295491619900,34683914569881133915197,33183923690242615170442493933329472,3783299521305122741461758975042,295010370147117773816503364,4209143639198070324807473798213,2080014525801965701904715870424972638723144,22717170333582096569909088356572233,1257893375287558382342231792715,3783299521305104727055732284493,696982703330798934589404045295049543490640,30107896902154591837265,1045415228786829455761797949068030960082004,75731663524217719672497119274487340461822808748589907410361429,3892315606715947087957032311894,3852701525458814919160260336727,4011157850487343594347348237400,4040868417629307667988055333977,3922026173857911161597739408474,3971543775429326372593704377435,3852701531657929866203388451932,3892315612915062035000160427101,4050771931744475763144120212574,3931929687973079256753804287071,32129238419872409224308235301198944,1260188561508044655911585185355918483312165798616964194,1045417887567339584087673761923824240172131,8564172228633103999424672596437389975788592229,127614975214273275823576868114226682982,15577999904083731588509743625509991,1053660842088895054864968653201357962073222691227376744,1045417888541014099398050326985730058034281,3922026176366452178438856744042,8337350466872558716764393869352979835125390728085119310955,75731663545176750036340951550789264393495943923541542739057796,8729669328988292655387088162016963122824259387315957406853,144702668009161952727261784434052576851353213508743,85080409446571006618140296426451836040,164844069010805937528557847453176011913,1350402613336522240233946066489203585358988,295009779797226828402891918,232140471368281353145556118,20528264790459984392395556168670361,29856974723800339718409384119147675,47376175265213785755133085410894419058748863110484236117553880107501952160,302266581756288501004999843,2505882020892058069515863891109,3723877189607782855722345995433,430406665797251917004545194,628653450878857575508668128773229682174171443257155610366502444211,295005647258153567938288821,8631733317986614884040376320606225878517219363063309802682,290170533230531735378205883,411048357058066157857316029,3367337155829698736953710189759,3733781915305948501027127827653,757357466500231976070129060967576247906337700280704199,2416686261453080059648357342413,2337458097758224101335254605112,127620654982296980731440499066540956987,6302385011106477286179856823718915660369803839822986386786,2337458099824367543779434044772,2337514919485463383940321647973,234619127048220929995541078533482880364,8564041564191484886412073676820866642938568045,11285505693008077008298788310934308133608365425,1383035157873970603154548460227263129722230,156864482255269084122517870610877521274,5082265909347024365172429729487232281520630113186123781334235967856006,5709682301696517112872505862614483629014392200,168167139000268227063099299522192350609,4715999876614382483101555716697321657818538758612916829640560117310399409392793914673846849291326760474680831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9112252906010095800092889589108496047163930934207328345309434089889631313770866299666731222669905185998105847134183809917806140429409917623497774180283390291633342071835285270486989962778474277610091630066341693176618310451656648982898058042928249264450915228243473674766171894839245873382629951108205911052515823300037978967487337023403798833647167557653844834217604427480783645811459056647077026506486200443275867945535053064311357222633078675409607379664185288732895030916923899565190831044760831149421159542570890081025050153380317339743221945302430885741618764815918083702326749434855407267296733316344809809652482413228220043081704365880860592394022675794480922678152789906354999696562939350866071178575000127149852938481685839166963333436189090374701689774073934759517570003401388417232639841351706956132146677223344691238968085917967135919229133389107654067980543483439772398487561842534370078082286735694559416076981022876885050825294644251542918049335030130551366458455415784413467989450948143729733576096049098384442408842395064005692082943746371321653876381830022189190176973256384350925591717231436658395312605068589919933066848291645438842369683211545080816048462718701091074134939438327226452191012435911166021942732058911999051246819534380161718436745857883945396213313583280272206941621994066673667946503418704672100761156181366416740595417771156845380434643386435060625850012101285184214328267413912108586529540687186399814157486057958154666718517639359388032713917302648742515605010665718415659947790940725064227915235290509313997167856868128633347362328765343519169653526591656646959075998508630413367296885204027834242855250994873659936918911438465178702033856016224038665880352943924823003659882222971643118618531065063137917622232244745197225625276971474710414064566021304253902526687541590203224563458581316094821028530778798778800163683684644849402044858973301489633702301692269162993254687234127058042643058131579971988912316448802566510278344686062522888629476036327476917435942316596610268605219358975749777991120082713318986296180635952478294004042229466706411835643604525323593260089020415225792695869194825655723454241149494840114691207937832382559704550382320407657471663323793425087156153668147963218143922461279076428905325267044246477246498481438691379010902493444574787748170582819477629698929066172389872352421908892584733625565901479389463489797437597135418554609672036803809229819706431077113371136764128454590770351034412428914564099512381417444333175269762388510269020088468539237916995168822375185570039000075269231246125106839593052175360112978216715113951664842800817809248023510245547448896906093150853355572676267865988092048812521916437322162164596330213117862795773353774950472894411162202268924147276278978813087303866150241167474458808883495582576431141690793389921410592218864635731609892873516796117962045951200406477283819955229364906576723044284385333700769994960803844303171966087017428133652603687254475224584666508548710336715531797539564767197104251165715081708931958806331307524034557747763289104566532171313095203390753377295173620491653914629556420070489928780902831599503807977731558602229381661010050973476762951009042918)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8631589618392228289453823206985898254640938018862589484743,30506011840789780536712618436206280,2416686261453242209030447603401,8564177685115730676440048972730814321442102990,85080896402660023916952910240332816081,664292329748109851069134687919590429302483,2466271563903627561578576092895,2466271563903627561579649998560,642511599809138600658772494793726065516261,411052931922660649335398121,4040782583748739252703300099820,28558900518836120564490359022722798,162184315222353895374032518914072780527,3549170796561997552,93912765704200193931435984152273114435104329866993,696982703330749432706229756585634296471288,705960024374928857476863764018101280257618022950201321941610209020,3070215825937757376390993780478,513810151120622790387408639,11330107182075910308325425778115330106495868672,1045415227001660459301078317927423170191113,37635321559668350361357,31436620943808122167056,30587141479201287606885084151324434,28558900518838481963915570269691668,1328619227943653189255740617620301629366037,10705517505221739459450819668874068204174974755,618758730950401286428242587184314536908815329216827095386590781229,1045469734437225426211132762612463038373679,295009336552918512686440243,28558900509164714169720502517014325,17526131376889907790096122354638647,229721734285345357396647737,3525783811222792005606631972666,3179468057269563275481636404441127399561717983435716237578097097277405634222038843,579274657343784501690655370805927760746330578144090486994442526526,1822452069758609631605758140223,295010370093004192631004993,3931929687973529689284308770627,475120244689819433395429188,3793201823100162274422406061893,85080896402679373814301015759250825037,162183098000445252827989659291618385742,165508683444502856727591151859572678482,89162127075859609224917127582623782870953444253523,92816461070242425909971282864822228425846380568404,30992789678531565876379096182628181,1252388663997292364165018034930467882409815,4209118242457528329997435117402,162184071833435020496361457028596113243,31436512846421143691100,162181394238416000578664939465803308895,93912765704179590897501317956243105425669984526177,93912765704203517001425446441955373952755030728546,93912765704195541633450736946717951110393348661091,93912765704199529317438091694336662531574189694820,305895277099960715561475941,305894244352561382028353382,93912765704188230879473919909416980171561806765927,305894243721980457644040040,295005647150034184015355753,295012731564508998083387242,227303882646116099047169899,308307963849053923833487212,308310325320560923475386221,461828407164722774384025454,295004613916182279050862447,2416744296976890128236850356080,162184477422205972824627250504228937585,2169098254481609867387779129202,1257818414802435851724675293043,152878502029946001881809438293377425268,1045431180253064453054769604046302927265653,33507134947786305012361049418702710,8276074915343749669611879468179319,28640030157251760480053460383965048,253908023169185266345754480522927447929,84415795567515961472821514555293179770,927948317252201991180957397785056097395277044061609852,76739923202985178286896898831251513711099558279283220760698750,620393787762087935201043542103521454606099839816690817199146999679,20203696709534335942368281015361409,26861305925578472136579,15578693235143674171444651720744836,15578683325577255249032180760846214,4090226434055945436083524837256,1128489725920280845072747949916999341935979437905616778,2416720116099134412842527727499,295005499630151183516180364,10127670449136593311019204895258464452118898576031705800589,1017742977582198282897980161944188125007675701120409486,2268149173217337386396398952335,38874814532820251518194139593651551508813246444059404472514405413935062929,4708389082714456067581304144414687122626156587805153697687,2476177510334555939558418128796,19797979183146072394007623774642077,8564101457212512303560775245461622608483262367,29856974740725743986942751649832864,155536227854777360888154419647360278434,1241477695182030952683327825397668048773028,16876708002055585573992883529359271,169496367451656182199325760813254975400,85080409377227024261376313574648881065,16876698115462298981035733346951083,3464769508398987387342031472823790530107865899377637166133803513323494,3109852884902137712962876284903,628653450878854580526259395225612400321327580981580624471510949864,104452971422410114168845664318168406391625326187010539709678018963524968877128652123437053517786259449,70711159340946349130058762818406202396813060950150442736590842,1747988248891491125393413538904696008635265959630517802090408481558101091287721421524397400063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2039884192156284734746883484294585848272805880993021661642606800826303503949924068676473288505550636785218304935264283165373260094050989213181574016221451001128847577904515462059484825577767974486397894254049332589997419106750166149971877218718427339269634443321042149297045864817318317257431549689092635096985465150060628570125556754191838797611784815973612134914984631401424465020687088053821389198684533219812974141794017123212507216604897241982284591488090013412624153115265876788927415510871600779552502357798211555569053038436828954089554522074803954621804777089678485525941385823699448849399583643883869727642351110165621573942660219518565209356354961606547309079550600880036023476222341128289729598164370727437542157480998026525433972559444833711901790725835965237476205248740351026346400262104487747682644489964695806667684219137460347530444568610828717611137448076528367139443743755210269772947465690888938692925983901667870483771159752452400078841020965470932264393863968095799973173237101077009520935459288078204016773335040511744141432369100713591105662333509657621050024213528771456834790378012248496850963542108739277112672652972089048902740084835121403429989319247138464379564850588797177999514963557540134683543129805253562812438342926870192050129303490819167413275303294378154746758855495025864960172968858188587325572474348026071470310266276216402472630013263806366627273961596809841541327696328474053798061898327421172644564100186815682738328993166422997940710604725851975963115912778796948887230357095469684875125557643824826455042047980853594453894301397128647772063508291420860893811406097107189594539909124580056583781183111645075282327200432959210027315365721925034464456507228215110529946114503792181774817704081817354144959379018648544988527436576435051646751141787393036075260801665763711523061615021740502335706345326572295558161765996776485174999371876972875412124218428648172262050188107207723148275287209126821834502929645235153060970709749962802564085448706433676390718069362077865193368773282682230641574071940557604113642701957594443133625942586196264603576054529512814935445585360229658207642544177736431123893351160428828819292371666635978311528970009426115044156890723768451524645951702580725729859799440293496479821025352751176153641715324180679815062682673965455094513362345396414275790356094290190730890071169993299313596808230147434382327096681633081628436115576967955946811145508886111356667306691776066995420894805465026629917781438355110660708066523126481790467447776126830611229655964925581630688674905856947919220433295708240593648362943851429025153752025436299976624455934742956116816416725702968080819190383091907188384798814753485001244747522485163024426541070380598369135468547762291778489521384344046191588072183950746329060963926302201421957929967434020170354555765209825076959315219019456172482834539284210676021155374502394329430351849008176895938484391169895042060884397162898595105356923800984035767656617218192105646868369812310352168821372595654046301298080993673636728276446451672162725980118667658532795406148934626474115591128598105788588375133374292321718002235777344093251141346765124917347970388466939955623988678357117072526471717097903627002304990671930234047870435660316807431686878096371305284649102609917)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70709982156867038979312870918037096390240020573708151253246106,679631951825651350890094951176906342563858513391726030494179139750,249914985616125770868377612486201549086,307102579389785553017774392,305891440447455566609850691,93912765704170950104222418663215538426400050422135,3723878398533872721526152503673,308310325320560923475485051,11107099725437737976175302757718468674631770492,4209126706414113260084251730302,2416735828444972180933292761471,232516856279787085195616297848651602968327673707081994768665315431329657954690,2297896001934756937470709080451,3525793483662492838916586086789,336095397918854265183117703,295005647204103772118819208,295005056854223827994550666,208699099416401250836962598248717394315,2971186666981141018193452114316,70455412472758985807693058785398694285,1546370693509470987077466575958852003045776,2297893584083135722607916261779,33797804220431612354964,162184396292547006478831984024659960213,165508683444502856727807335636802740633,2515764992124387369758626947482,1361291651836667374627295466815746541363612,1263270388984785598512645474423737105260957,19797533476369140695613594427761058,25477222188486942923629927127130532,273244834823031467629715877,380830376133557547476656550,249914985735011550138163401096981127596,1822459324789465032247671529902,137396319766231857243824705307110675236265627623862,24340010752750362258767647353643448,16771162286933897808627440287483635780763787705,721428273660815026622101353256679921512341006075306432,618780423534930339255693619620049917781744713348358451802019144132,1312271049821400737251371363850716199264710,290170532059437489165083079,3464771155711938642290940971370094599650171521581337378039691775746512,2416716485631858346870792430034,8563976214690183759764965606263517004880290260,3464771155711938642292402785419312089435472645920598427762500331020760,24340010752750362510993420037792218,1881894954818214500703236727260,2228543553112470649139099869662,198285677884097350955344351,70156093150741985359994598246510929508542896546272,1328619227943653189255740833804078859428321,147559886304580502648632154123009008100,3464769508398962867414108414065779422920380688926415294246353187545573,2416739461273719729719708131814,3666868704901923072204529734044151641042544093143043214626471914185195,73926506804749495293337272144682156658050912509263289814131183,85080896363065285472934575514651632112,7700155583381474121775351945533075682777320317210180395514,3464769509403789543650150636150607878548163114371992971719590963749372,305894243776030252389769726,2080014525801965721247528984259043729515007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 134247339851925710178587310578855768611469762089787367834929054696036960477228971478304058754695355574398529844469522022490526492766603365004767694291150402295642248965245832921068216851507899768781205220062089278296348014907402819189959105747179217211064326523095601441753273205519962878127854030930724234182387584613419761577513676290396494024090362694263003544600808977768159045320964025709167935891423103390024077861349071716629052079057076593445376266815886406253262223222502597046838117233612445423010894423827571843957143327256575929063486154584139562246704334585455560851007474744440099498698474043195277659390319464936797625261422980666754301721782405301041850068803729688277554196659235727194740001694730036323766152687707710255507697745478412884101325562929653600526312787509432590156463735172472480606878963176498098852605392794264791528952236050137259300583445522938695762256732851374544381662252118885860246008160338397617060644268053096666775670077932104875876712520673308870521062900557339741230658410858268461113358292133054085014313306449280777177568580684441475564530364119118808855183638766113226398754013176482319406692107759831696567695570929550748536765483798940881081842722285921068521436484982862833754571271262445184639220638827482440178720561562896891013182965334469613611766803271763020097385854056181675542580415559411130013654411228872243967112586279696963006004628368939292815547264686111829468960609240510016219198526792370485068021508531699540852849535366928748445990069114638871785764653574617219059773039913321677724327825490644711740869098762335250404417120758353072779252356003256748387640532464388676332202224895742870749550301864457301573468129967593321557088718193016673283839163619166304942665819418918526135256259908203500543515693808334238437987135846067265829521003150508105403920677249199125924327494082310229236598287024607666637254821372134677597492042405626730340135659544643505496510725310631729279095876842780728989484903846837811491132391685367752691008906447227558720713080161569783817748479348041043879056536132601684949653515438434129333717789884051183069185153530711265011396953918772338834303122914470854118859659346969214236244181128644886610860730683888085845639615017197031695072222507830666292822949582702340703389501095052196286375559758132744456169421950483145020198414109710745294690877919348615399322026590525989408265984341438213905724671317991361603728417552121453120751925873988138612048386846707673227997780241565459436508101478466867254343869753580482116592128588412107121157541318348677346964531012771606161581893958021210838538138301158311422336089359308985358917155018267185993146563387534491988008670575008431812385403841401954114396255838380076348488080936465246595365903090057858759957394552658128474265810733154422917242182265578363676061196174930715081403506869814509163285429576501210464846242154778113537148154712544353989755506797663612405247120460601715919754106884431360325181000682267428445357781439261436242622191717321632653273725)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3464769508398962867415204629502206900191995619760254523688840198005259,3464769509403789687323434380165922013999738686977396573182940414911000,168167139000267018580145671045872886297,232516856279795313521945485794319078250422706719425483605711884131712969384481,3464769509403789687323434380165918690118423126353927188736914559509067,6228636630410831209535357840839450671631341140766962262624,73923858245385385619517095773011655944573661146160788500849252,69453521830591311952506971400326045520570320716079172196471682666590140701113030581376210704498729702,284080520195899036138486124061475076150397955637538637185601576115468199142140,12750452005577829521902112760248933365441512849994984416843257210201452336305335386259595947975466,28051285607744441249091981876002110666163734925674846894345837516786541425,18824027328157957710566546867757938,568961882068978978871123605401799933427952474466623718699931696670004012317609637368366360221731930284922,2040858884641193633654262872216261466571895895946773323786509975814881009543481675311350219727471641099920960452014008757899322008575]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 284960741247718331155736421122697404691428711245486959373219997776329993857907430519262273669103850115409065142085109072875810320380442085251407220726617461111222078029406730607799802452169462087456825636906627896116822193549907496213837093990739787770622672686768985585269821855021315977942926132688337977310039547841323010639008807560888474029666921453576935692954863540281934490633675612940749494757499425965097905834115539835694285474620575971771528211125362344328914982321330731862859369583147046605681921420148278110923596645553335654088397686347074602421610299281878043226852681101877373170838090619595203981352661184065408690621951879304954356295328357299115760376341567687062909404306634214638617245395883647905069756344235023689448942506930068499584710163781684358833975353552069653812426001514025664882662797365467649585505335056603521562967726981336709532476228466947924373888699711158252288182478247400982880452449733241210949335224773534145673401333266722994126603380020286204038559941495947159571041218284812026972019485627803771867304819978816398449054832025333506960826731314636899353520613730398247689023679973263778091268912738769917276162969502306976440929313400866027164151697926076535817642573134718823328394573787238994780018564022399859157218290027791699976449229428446452600967989594734641063686996048597999403358834207417567315183321210840461840037183287707910110152103472475718684298075906938990723873427328993510248508091522367167706884824896467037635591249573275837138850497358844137465108394992506140294649250206249840855070614415241017263579610424978811291688795717122074460291827569438766200564478736989264816773204695832413842806891306297885180473301976941162726048710093348203252263124294858444343505839484949813215407463038830787798146645106110017258682031699943354321559887218481318323780532962768746024601739114134202166644346026994920316887646674360604711792530802376025266914568319433933013477349970250568675042337337330514762741222322591636199545285728810062040212238737593080180900072405732589595280598358799794156197470631454473296253325786556639907701189761639693712635920271363316849498977328855604713580521372047310423026433151213806106483118982413273310549717006722164544593621900973116896654037783622813173724809892978095580210623766582311344404033719038369943886508697832271007185356333177636495807633201600568281468136250701730826083118794252385353924660364587869635095340310471760963376617823875290991630283561951816398586580933282097083809029785835948221246614897734956447107158396707503813905052234098261498640169011093718509712998614440293386693764999486952550720024175035461072077119658397364609227302891812659581187394436507645464153676098504558266639827388274063921230730270624354420764145828252048059002)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [29856974723800339592255804840256703,664302963409806939165962981721224153736387,3783299521305122776650426033349,6302379023334269163248671939374457076581427912244921803974,4773916768136045835,51629088944169554110833035527611261285634434421886347583071510,422945496630636987275944194368437844644226041186172446774349702426,232140471224124361615353215,422945496630780662386699131600777744986306472381816152139259356551,3464769508399355186274762334069514848711312636821790973650645533238710,52498289886331946775497618912282359406086808126637719224637342845048073616895067293391190607100323271,2287990063768834666013166675400,1252380688629317681266148643609948043879881,210803188953588192881578341869433387371343144592481636773929833306146462410192,220749874754024301791459100422337308661801312936751129908046412861404883592665,3464769508399355294029086158838363000150380352936725107770471396320757,1034928674226140565612086361450695596718799409518743181812490157053648425583402872297724225023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1337294182639421712148272353849425469186161138013974557933788148365540583000451234881121356191650758947392058648489578315900648743354811490026579380504539779933990620631441081155957879732326071332725916912575861042493983747077290659867661583244369981895454514848565912630624385491262725096627431693823708974546353482684757934519045787162796082025924410726661657645722264995403850648853981125385023700029860822983668218319509059836324509947277658339483043973234379643096903375094862790066054899094578681354474914635187693057069357377461585971885784062321984664397392511035451166760058726867533916029371973080225209474201055045844535898846524892648741410421985852034634367090813416063696400570148006777849167908283577569917540512803428179900981918287557500360120845443247648875297111000904294041838331074784479360479686687909641299358974900107060824807900385378302936852949666882583245735440566531357381679962081653944774279708311117370556477662862048792825632076265727293741253499419836147892166774389103660123692815663782872736867813873835251719629934467270948088833699974661571244620655003478250742361085567484388042326332701324237006432060565768105127114327655750462096637947893959123052473393635447227354440768471319045658974973814818040333696993121812487818558696720067737102259249632073223288664717307690479824718117458505698089957020504442017552947487487801441128995767871832217143222047096015503646637609893450609677339337699551066722497608461595754729729997065394539506309451931768442789023012219862878721331980720476616256629343646028031055731993470022657569691583473599701739829987798173367886272564414860507956673898178145304741580287785678820676005038305138827366076672792695680806045410763569487902512388001137306824365615865106943202203910553724328093707955338642201441806397077684521608469083572463664295217886091084809132401311616628090921742646027769601725058921685850680344911526918390903089185770159337569873571163244276002118337279175776305086449270488417462041484573557826088469301194464975967549648373051978040515683445110380850343490903828485586017772800624272741861713127377338722233368931874802386395445602340765006499269594171058649765599774451721594050934653375977162868393060375526671922000355654555802206231857323294359980910058625098451673713101536064172019952374206011698926494119670186319413692870044240821176111167768653813568537103751844846405045358217892581503342365872185709082547221099459657518405950132665525593812163528877071395613475484694020891390417303815115643988918392653746885172295625080687963335161224518749017899464335752394479670088992597260802940827363827940280597813953482144726903277238852108685426422776792848325054681946297819121769468567136174681086904820018098130423498503095948569447589687534205750467008544478354077981780186334184800653646761981)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1306838495002627783661404677102453683693256,23041778061239888141703923252995841,290175256731939309749282562,769333376648829766757806522220158047952682881274259204,769333376871858996814595693697176886654042129499596549,232516745730440198655763000618689013421540286463956917456273389859604330882909,422945496630636987275944194368437844644250219702708854545919682429,769334107801083623854299780671878990976738849513711496,2327187621444804987976451675425301201713003216839309239420967369389054920768399281,34235250243962821481547841746135283368855390005287109485417032708979763128,575683578821810902483848825008178876200240472183436373030932670056701406751813145729671272263015197485003,21238985384996440450402501382383264694547250687409644537879965349307047722440487025342412056968264300082737840334134271223807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 11241392331963298785218701505509450780073256098538769758611969138077789369972588571237046386564465185165917907423226497512328850640577650019455421420495281635618563687046740521459508734698400914311811266825495614642768777981410504275270205479363284399304595045518714127658559454720668228567897312285349701971014922973947888384214865127999943763439396042653675091137262719883462880776930287769247751192486650805408966631349604732154637442733664754334309843264143471034761404634105426058822015706638238674431366264912730295758742661012887019561593742336121111919525922115879618341202910670882891245082728319392252890245093385816253756362422844626563826286503658207663152931762412669307605321430392438215859839053008063612016321132628994616389574153331005380027687307637542018684903900671930523299093007405108762504078023636659806022409492391471213793026059348954900019792471190576753954611202192855237833343106369163283986480760601994830840479404822057180890129552258853316156089413376278983009018533504750564035533785435041936911916232465394907608187828635516462390296566647391762630680554464966243280644626009765294771805716774280065559511369245459513093585144935004118439555133087114850494142263855950026376098273302557514021177867159212733472095369852840346169524395253882813472245772561688303439465065244814889708255387783303485509223070837821580288463142233890372559492999369010351592058250214073530558963098992259778343759042239962920542240683119342557539583030897828905802307965707561424278635469978491454927213485646243393107728227594045576819400448371809719116553397200922796833229979492132571669951956225241107447023926110404429307872042713292951695724318122275427486804230648851910969105240511336875763687850254521692499393063832702036113124930209850010291023769148774034209988412625316822747308800769121686513035900292725134415313988156622410529513110359445960226284391746733513786911031975712716975694465002944234324475890564624595374232323764220068009946491261462375859981391830999438137201276951896308257008961196869667134313017425476706678688365375995051585617462120589405541976303794684894274085433006624068172318944663163635413500412978722933402151494231385228699400575708883362981679762925290442513647739828084331790596456099770209490733818515546580941135436729861953377715420797720234469663289323920682452874331442903578027661889512407842884564863158096451009209694872422704063841482878784458646175827413236420493827092831368375118455161056419225952411391520804454020860293568299698748627131461482753751016811756175354901802582368838573406338491697151060806759486491479308790041206594833108595243116335414763210255775295467779889340625446908251022148231073570308945665682536209691391111738167917981813944728208257607825)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [302266581756288502347180064,11330107182075910288518385149549245708109883524,61149518437970387446862592061469239429,93912765704170950104222401737809684623766540167303,85080409535713575534448358878604601486,162184396282638647066781279598116087982,251482546378121307784390849,2060145021258005580073203574978,307100218206544118195169476,169497097677786767327776921869805955269,2416691097156358493951907244245,85080409535702692103018822832827574626,25475964284228668315058909844973942,305894243776030252389247351,20528215249891921511571779759155611,20528215209993532487452098643896737,51629088944187092576501358838796890704504426517021477315717572,1682719543885077134558204650001637476593015529528966733710377087022003275167848631691230587345,51629138010984259965865359797150282035857547217991191755663826,1047162329672229866413374260449523581364578300852083919264564262151083973147187700983013485055]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1796509896598083969989804346180259060777769611626526686574259442347586354112231646635159800723770464572556710687323858178037129724042297590772170689460136271363488382594665321633115676054522056791098907257883599540353732232304992871783315682744436976131902831295211451847430321063136863073173562635093902026606439315603641214057185416538371007274485547182725099587367823769943766460272804108508435402836201667384072040108571639337776821532525957334038430635795923541577100773550788593135547778496671572607666723722562862690289469589999952864290536512886387697190535888737859434708657767056363846481124452500215728505077046569074406417369991762574185646488127611886297266751140113113095339058276334461810996953759067819211496456141690578561949870135258640863206299846305136517809658657475272626758449066342043589442759623785403013871810814378231325962994009853708844505060281937843442281614319138143170419150535734423309345579973689556381912110929102950040227103545068938983461861979226472817647594570843268343284567332860757530437563074929940416429395622798818880916708851765688717809372343353440164933172190885913541607262626241741999446496974863754948725441062473365007052800703718268518499226886958460814710809197645003861521140138651950154981923798057805458381007828346639118310031619024135518361255173197544238088299934414147322956337529579842658401952883249150673600017849281321343585696388309227251192174538921269223618211172576290859040725734458550400208482209490309118717234107634809419928365435972447145050667673223824288161261303261402695574735630397048816745547805030776285373453522856767663344202654693912829485581038268092277498577094432470940250700120257503909795156081150380796933068668129316250976992975405190692269649021207664998629589753922348266952668965643914966947009360732204102613586283542861699790052396785540171119461277298321962035549056400360002872788535232311281816405837335587647454440614058038066991048399487467159432546270343329947314278421755772991168862430402591132195686003201270309292468251631488971457048783323819876940698855135223227319615353891364933355452682991285977738989568368992790997924258869503958599931134346274106214162647477631542533152789454627562036902252326048039885422458350400595372986628461720352367245127283918466876677039082324336316239772167940357338492980859427469746300640299938668717916166851266941601108634665820239085236654786569529132115001274555661633156020846865184348592066682037694225674091580303592618854958461981775675265886478721066786629062193317046294490005704160504385160742193685403827768698725554412858873074564261612986873782958481908493451381909946886887086593400048340714211398741601042104977112580177998996146068988878276109588666213217059907308566214829312884965987002997378888768648147528602160980583563733156778411788349179924234738364147374492174407819267894949946321454114410722277705335413153760)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3486185447329408450459689593410,10385851610442729025953329240058436,3723877189607710771740029987397,302259497341767516307958342,1350402616338358482909352967107745107061319,1328619227943643260343851763732818035747404,379619974628471217819822672,2047347418577496177410013833326671870896722,1350402616338675437877422097699664854395479,29856974723799454148540266781780575,20284846164661863190820626042628704,20284846164661863190820631143328353,19797890041791246993900453969013346,23285474029140240721545706242746982,1219710258334838891068355997659837873007209,28558900509164714061609924083755628,22717170333585490824870647099402862,2971186667128732985183248460400,1377629194593331959895709433263409204308594,3723878399419406447471489755763,37634745028551598254709,308303831273901293109586551,85080896402675740247755807804422826617,18256298122621367925345027650792063,2505885652245102165184879438464,2416716484598732565962380061313,27585225986601521151314490605480578,500954137036049502311660617508715479313029,10385851581424081560102206551403142,10385792145795528748373012304931463,8631865006590219168569078448739667117319476770460077271690,85080409565408413800796561580231371406,1377625205611181250367893848319298027793039,93912765704195541633450736944207536547725512190610,769333376648568423253790014074980435260234663071754900,769333376648568423253790014074980435260234663071754902,93912765704170950104222401737809684595179237845655,93912765704200193931435984149762699872436493396632,769333376648568423253789885273598824965892694241880730,232141652212138812049336987,232140471296223737095269020,30107896884559181425309,34535439787401395219103,30107896891158667111073,232139881000369397924506274,305886569966517757754616483,93912765704203517001425446439444959390087194258084,20203696656335105760668918731909799,475136182460442759760325293,489643292295818309856799407,479971885738901276459150000,35422018535405177449142,162181394238416001906920564950337727160,9367666406614401646349719095611757044811957797764065045177,479971885738956260898908858,19797533475160657814053705651464891,2080038451905889829185634858384307138800320,11463966107751371022519388484221026025193777857,3109777922941762106782305299138,15577900838654786720336648629004995,1128489725652601117975966919561497952188908812475804356,127614488228432588200351466005399153349,473927257325489637652703943,479971886423562783526234824,470300479866645750128585417,493270070511390095652694732,470300479938712141333277391,475136183217170658032102096,15577940457572337426774320805456593,127614488228418078286394785477276642002,15577940472081513693895267054529237,478762960982228530670447318,124236203236469011258548389870538270104617715116760,16815807311539066509496390073002473296994544346,1065633463011266193284556660402461023484152852896688859,17663899903462152412705524966457129198620158684,127614488228443470303939665923268061917,10519624119623435400081631005080063346591539245611714423519,9244587835104583728328996034019015050939442744123271555809,127614487970920505485937615154801191650,127613190015554162245758587489891789541,127615056294389252417695153436982520550,696982702843813119293798148591810379393771,64475022336393367392896024818330774253,85080896363045947382709650666074057456,166170051821054269872063601293450554101,4233205324113156694612283079777317688325033826695833053739838184794876,127614163769323025087539018849110141694,127614163670260012813214046738741013248,3922026174891271129682211678978,3109834742898240070094595468036,10385851581423638838244436716858121,127614163452351130285776161856374844170,1361292982525135343816984098966796717665035,75110144357079076757814538012160076558,305894244640820340917938960,127615948720404558945980304582896528146,232140616978440181561404179,270827720638989863851305749,30992789678531565426005931521190678,3783299521305050683868794792727,2436561008569273250905637694233,128620708262804572127071368798993837780650192317211,270827720116697672877878047,422945496630717806124548445752849383504341137019565333939359755040,379611415068972046080715553,2416734624242041517306731408162,20528274693986792794075822447242019,93912765704170950104222401737811287920627046853412,28383391822681349528755210753868980421698515382996245186116967015449013029,28383391812807117054854566950501391231039968320331522455139920151248284455,20528215268028023045654385540901673,253908023169185268706937721962045549354,134466714812128183962165196836142137677095854680875,10127305266643335683496221172465478517476278211088035752748,21371462704820575837724075166352389087166567694596035485061323122803505406398169918253,769333376648568423253789885273598824965892694241880879,19797969280835569374275809464396593,29856974740725743986933940524133171,8564041554221220044535955786686625360882412341,14929656102436279525083733486218040,2515792797565920545211183803193,310731276192857165054094138,7601752612737607811669547053758627838434506500152254081853,127611729563191437644585542919580166974,20528284597506073771256902223309631,168167139366743213669606384996032981827,2505885651211868306681233517381,127614163670274521694351237299176614727,499301269460948690666629960,3783299521305122719464814521162,10298944755892027024390462344463078662404712741982819199822,4103816290599479792122311665905450514641627983,455773741704693684087204688,16771870052986848982499217930693102550410668881,85080896194686101006411829217623583572,2505892906980683531276208974677,380830377250542619678714710,20284737160649179937807856760138584,14050111999966381715236237859570050078838500190,85080896402656397139494066352808700768,162183098000445253270765571251292351331,1361292982525135331724626327328187385654116,19797741455132477205904000393685861,1881896165367455693405659704166,33059159526048434793320,34535655960184314309481,19311171596153290128352622249683820,1328619227943672996296959893883611592534896,33945864616762796944243,249914985616125778837641376060657118070,2446464529326170044689982729082,164179455290242274341624777404026203008,1045415227650875848116738128591221675928449,850126277130914881896612023194734628237969880559201156,276872350151616307126086535,60264884803325415094641858166072846459256632660211421483543436,36750364191117461695375,164179455290245899788611870686937000850,1143455502731183454441371067261949032744701708780645268,232140471296223759107632021,11330123518949752549492029834391254592592554904,11151418072988406517490086000481500465350060953,1350402616257228844494746285356974880500637,305893801954967178574834594,162183098000440417124458994789687241635,2505885652983044014312990747556,23041778044314926414897535674624933,93912765704170950104222401737811287920627046853542,34536232493511633546151,2476164203885642158507863911336,8564041554220570829142302652349755406967548841,2466254643222392087803586423722,19797533476369140695613616439700398,127614488258160077204052438973808290735,19797533476369583633679352491682738,1045415228786770024964078385263516754455475,730400066658590482200391708593894833929962377007082420,1377625205692152407066635480388357027015625,422945496753392293625246934851943558363013859747100219159461407702,769333742425674315722695705557605012668948780225407970,51629088944183073447042258987476601247883740343008817503448043,3464771155711815997745955246261728295296402818494360810809813476748287]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 49688104784155441724832007061378321949100051199810584385173684447955368082936048163762043018023904043697569943479375048686454911822759994559354895151296127618712629789395190331296939511685135095779125376613381357641701824224618735514769658877444160216539006873494962515904875584314243281573203853168086686351768617016060024351516749086338797069724945932717606828589839155881677929167793924306280337831431353325980910281989823697108806308179660013384585083870980429210748708649638829946779287846340493596938240166956827041685074329024358244427668846235902822247166368457343771842090308460018732836182090123575669535466235193915621814287927298374711507861008273951292621427690251747550903386392395892932679179905472579909813523454659267313219736672099309723251497331999479479646891998196143972921201679310936475551260375006212967557986765605165469035990001687721825853645890764172668252455988260744245529410692266004617153690569108786440602698415916885312948000347291483456962515686682075154291501728234504508146477201107475282459396343447319846509296927157630765039072075776470553907255292675316693230256442234926754396973288015752627337115623891524842872259352584213059464429308936528039709977678928314629752089652863590681584298871318692352925670103562235334729464702033973052840499558595232186772882041773433680279956293906903018711481825953910159446497470289782864574739313941823594335420078396600871543186290962692846770263610798844816666515286826185626545341526126331210268580525205994387408941275023109499643535535606999214843869798783006121601081309019556423653384583047189037514291582812512395561253817758867495178267539254369479750939712936789629172193926741734514416111774038325175360883574349114506888341309606300010616955652681039052177487925234843526106693208187175835842757289635346697544210577763223334125336472279234245725989852863029017375577448997408257612300291147038901715591826999743118872973278093293218551194580287638347716828476693832239339380254626598047786099763184986874943339145318562008435613220728966283437370026338480702107846360474470616755511837744846806177949274321660091216334650361466388061062965410851445616329277132518771413510919421756067384476153500841882365672595642992256553374115529532703469679970565052505608555032902427106677745933007593739794332401524629767024714109056892555462594582048088027004112802920913958970255249354547895384986457034554459365808075482982639931804999251305182939309398848549810795643655290828164189555544054976577187565225086125228191743621779982619197444430393596102118312645574851067967257150904025578222342885571699601369486693864805339793723817067521393065246194501483951349402761402473428250480550211450601495215902737761501342599826426182478771725414464888764585577461783169828384909901642352646235012433358671277067874188670991478252112645723163067499188271880074433101128467786428103889194898093497193952585363585819457917042252706036223592165738459874397380338320815848464877402389216629635180611443891706484924679106383234879484372724453497436295530283714399061484866880136686511290488928724135705598699582079164343178954104065749084102874898369638480789632710009198136824902162944428698117049923695719747835702412213118319392185299357797672536602985462007474690643574480046068240774916339647284383248626782791379330321098193533446384096513271545619411330137044884083302471611672549266959506159944792309399248515132203092868617823367119466039880593560366345973268223185600708954802561404947803176333886971099235252991554185251539025212336344439563557049442888808861302585302605417021648185113917407410924513220225561117924119479519848713841437644039421635865769337977559671157879815101025994931761560034609100)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [24339693802621833905945888663972889,51629088944169554333845936017417212791406594435166293415865544,27452034149688306281675,2278081712621916259063003360460,1219719562930948034764309080835206035483856,305895277352188717333228753,29856974723799011426673701659520210,1143455502731183454441776784789545631528675838464568531,305893211515041631793327316,1344958098549119567596820428321615412997333,20284846164660239679069400882588886,2317700629729882789383269002455,2268163682245922360590442966232,2466254644403037800105506778329,127613189946229520045777292095541128411,1328614574347375814909092237896666904014045,34805427035030336991898036299476190,301056475002731210129550560,28883300214535773545715045990051041,15577940461200443051191518370639074,1822459324789465032249819311331,10750124440136265792552397044748299214815800564,2297839181092961379203284511990,10304662541230402149902887970319607,71783180135056067456534819369097538809,272037975092747905303883004,1383035159821081902130647803398624713190654,658851136813345981480094502488827190979858,422945496630636987275944145365782922597016988437055079231714667796,3464769508398962867415935291112445044355067281137715377480157190696386,127827432791627300468511383718638767929485984910890531953171350836088711193541386879774170,21238995471910929558653315935896007965019154666769824563235796112925013267606744236301754193407568600619292781820919304596974,300476375192226620477192329533372358554184918306259937224135066836478663616876813952385606747785503757831137508077055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9158858292253638053764980845741542957254482015994540312393041276518645656062056367245082211846188383877690352101140985807622887154529763395362515507096619988243388044486848386670867814244412133191235812767092334187828384971785570958734071805531499771325786522939892642312734479272526330802818044672216410205514000736890650781566822887174638906845772602154295253666530965919525429648265760100701134075074861746096460187847405996052764621934788036003931223469943225335312671100675249027233163938207355454504415247929456200457681806052780081928635924654221672524605392363469145016928022582057262157112336987496651567609573873906113901870756147713402321873218682152979424143972266623331377727922700771363591235385497153542300732276737974656454766642535817202273935801715255054141738074199485547679873553969750080754698793321949283499586645139460368362471897298861746721203693344445409710341487787011290416972081262256205800219067274386473105678577182578283286424470651767542850202370827493780401296173885305619182674774840875483730094058865765350965469703027438648489170597408310807442053178738687216320718579948044830247407149224555438520910688286854599040781708487087110862885785248121249309616238435398200001775480870957704068413616559152528065789849914723274470121299956193324753872560814680245791218868473632553004001862322849606581246558719030516585939823256030473673396716246665130764356514068946406424401210357907439448801318345801057760737107516786776721207514813100664246078430368348369308201345591995706239713804819202146809261960579629574313246803918769470486006942919728871436689878813394300075242140067054742764841750172572383506088390941780282519054446303724354230525954469552867645660543381823597409748871300115416092184267936032237581381380272380736816092247380112170580268206564653926146108221792784043302909323862316496808826505740129327376764719116975946217209528710929121574752653010434241552571242137137376094471506448308807155757368305827577275094670380390855627488918069209674332491802392342461348606573854805126248774792216332487521623745973883676491664921614210511716768222587162939735200558858500181274334754684580003333348933590792911408888197649661001107994251680933142635464059182486118467540456623748394576044355158266786121345479433913742159693982673389802944370070296924327624385016248916324470620829013010864914263699909097803001607494897063778659877072041333094402169935892312398546552672594563319833463297669086092368930213124741563494214979973199198055238775232776359226634166710810326738177205212330244951839047097645907389393557733049062869656852309345966881601753512601117732160353556306271673046130811595134518234137061654384680210079493630538148216851659447957844570267521172277592267787216849286788961031854604971503994579312789972650227116724586916171027249082662954164095507760308901157562337558693134527055546231131949197728739004326156605696516678540882390920)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302379021505072561407338477971148186779067177472185249667,162184396074655050831618298210334814084,1328614574915491267409345690714395243458439,89162350121431196292600107611692528535012961693583,162185370066125327062785836501350494099,28337477783860356853654,3424229200164116336476150211120643415244252820984056534405936705056673,42186062037114068800573030123792893535423420164036524835529034198193680294,21203890422930093482949691335114156016521585433644731419516522526130384826,500954137036069310561805299013702625374140,4209129131350365186308995198910,85080896402675740247773828800002207681,127614163769315770942235457518901407685,20528155833606477321852210735230918,301056475002685020172201927,3783299521304600310704133353416,301056917670499597967962058,307103760846235939496800206,307103760558005563345088463,2416691098189592370070018863056,291386101679666081696853970,162185370066125326325096217538063249367,500954137036049498683407419134532070322142,301056475146855194298429407,162184964378319172772461361541666582497,278086146560290307428069346,295009337039256692760358883,37635519740046482911204,10385851581424229206165167360880613,1377625205692310888781762750324126901088233,2416734624242041517315589779434,57051008714803049815518701918399736973917774396166140147937260,2515726301037292877067958857709,310731275904626793197350894,276877515438073544204890095,127614163670260012812997849763612897264,2109681967413458076209518751729,281713513864487812422709234,10385792145795528820441601459138547,10385792183277394244725372342644724,19797899911457505734579183186620407,138255290126095239829295029126491549691,19797899945311118176718737043894270,25475914766627096899858909533483007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 20222272887339615481310165154736843045783060809500697013884740745539518648754441258647792884784866947698264970622405161945475335068524870445164027497800664615382167386545167420023062356129208492127840687336232746385839242187987407510122677495986702026171379748184198073299541282255276184864148947298834823366478966390419830131623437859560958375038573580434639205858946543957747833625342923678502455134842040644801473663145839811784324097468976425458704018752258416414309193217061933048812464299349398358045783027216911266917158879739572135699743634034463595569304020989451868021138202919372767994742447797634779164466834662295269428296196198766659101851809867300523292272139169113094321956527873495219005880579486523230965084509165385310751160793164719526178980737727835058262391223210835749637673787459827677009842432304968936704338974185941824611327624253184542960092649609681662129585851404195422604304031257881821051403008065100372003737644372475390891662159560016242461232833440519738115793257944931845164846821340607482869673130147527672998001075962577701764834180741088452039705268338090568064949048370100529178070679803508742836069462764806006072693401642514897795498938985208265570649241009812882446053803362204370123586340392826978487687615167564376625495295122355316895586484442233247835652642008662935490912713106974562937794803016069915473225563929894492415674936659241461712536816394165517246254083973715419338757411811987014325751132903891681613669790842583227780832450613114123413684971411325882110894345318833265019913315444008868808897888567798469728094835519493932059847462979847823847529715405115689724483596924645289490586849412420116925497159144082303879937513282762487269182701440393242626289886928100770328157435831507228670918429129185059960138188483119801448515731454782124595222590282827369140648821737874401456272391108517825310791323892515269560198394524527075838936418480675065945173389419351405704019425919844666725670902172765193199744943720860554939711016839072054709945100557935470585566498072144145919229159294553638035320009827893209997952971686041715753781511821415059472726114391458160606867649573394056492333170793276614058063400633683930136281119431297523619428797463341996983833226024273585318695045972796678498984579026144681566410934768444247189986314304495411611285583369294359897748015834487042506099284726367310152831079557792313167376423756527543273966568428331914852646700700496216700817806933061116877632154003260862874962877285753865329382986259777739835654455843856610569658753734316311133104288632388399961685460785513732575898183704460506287222928973360936442998147883213790576506164757239358839608693526752945086395442310324267365299468016496172816495826439862730669054658449380589639663622070327492475925864718131281162217655436305460409741909774237982673992162427750273489471826910226450174521866333025066949215318176651046671304867366700725747044463586347732002)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1045471064151890058146764542398777581678594,11151712112845665367448994356736367393067905031,62273557403547579319424927641579332016080014461512008640671753,162185370026511245805869840486692302858,256944620407258254342192065620479709308863135085209582902617898995761222856718,15577900838656557824017485021884431,37340732067866298298384,2060180081139954184440602865683,257529537037775644066328596,679631951825651350890451790326660275933890756906745930646935089352,6302379023334268950912474980708867964694535569251318542647,6302379023334268901905167922866308264073105902259183464772,332936935110038033632688051264603108737503101719607765834882479797311552598354,1045422541163636755806496638776303139402067,1383035160146204644282166191757789884100951,1047162827299008246282523129071167049882395180411158051490325623005962835461513688588774846843,34788266357333845278214819331047741122217991369826055806077017432284508590,307095495732091390424756671,236822488145297486389735908868460387094517747800881329200879661971123979472331569568689017515709623631202026278276715729019558915880476573101397708855507894992070128088,6419089453585215472177342853142544173732225259868824454976668542315113967984210766452860113697344666856733736624546723995833091598993661820815585791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 81551739184944849631939212432674927002470001734768437480522701616024403444472640085968077772655402977199686044401057972168632434776214463942850972699781749959916535441637917784489867818088056999828801521006712080197565084095298943683077464402628060750621137375023367615475652939536962347872346694692272322015450618157581054655181244816946027489296869079064838879379309492393126088942872721177247608928525981908995516826489167246425191835190434229704919477262864947396706262883234959859588031162988022197904674051090429190048925399006210201485169018247470614055782066446230065014930709932235393803256434670095069417935710218581912534874892492364566671469066419018270947036005116785490255600297965781636173009921397649414872458282032665938530137975831212015860871384650597610143194126391201838543603608413003752230856764202626045683456888143943715786666104693910829342394370100200673541650377719222481173489917738352192985694389544584584984915896727708785073112518573344445064458297071457987078114883233638475731463572828743805654906968318411910861001587145360693297685021349394547526742662530230766247769171006361734282154283205900090479845444915272188503732950016396620360600839016117414667255399222658888441099444483862413140785902384965528759157507032427350249172900666655437430551840694694210007241699910804225616438956522938332841385185296581302808949859281449664668375279827370962525541124505162410606555053793209076556348390869181825708490985443139097726815577652685604613539527845458898945773273493244591247896688659568752183738111572936442061515138030472974159148394728916098228157894583188190415244256505853677880015773086983378390231052753853297857557856927964925430286747376532556841777465349767893618441425938577162161171391408389822303501774213232224863477378465261561118770642899765715390361213699332393107671226254212048176682378054938950695506477583826922345972035156741210184976961923069268087324950190369167328795612005817178485751901565902777169787950951639304369403004707666149484097983704113337401397943731947100738502477613912617552174219446530157410672144639927457196905944111402117939272518924745357045900826409964846071369436672427550050588570792785708680188904443809519175645176794665529320639742809715206109136564335531599732804477652178070538088293491432527306715331538871035640050494108302960401360618991087443298025881516995165609534298060443999634636713741746690338039317116996602359618050248590232336335819343574103422847117007933465805351020152408285976799071517421778953682977361650247041564799754642152490906219537668628706383132438834851189808726612487561638805275168366619179596005288617939500445056573428612755468166020358737715302851858015974308163177749108149114672937333895473324030179923254110818591967676248895637593748611937010905058708206414225094911703329659095108926610869154894756157211151102)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28558900489821015503961362915045971,10883809126617787026114881788315621924576178774,93912765731428100197094200892244402447528202515152,9367540694089609620109316555130644575476742916717775991505,1901694739825431200318865027794,15879176005888971586295312685904954575046324955,1017742976913154140230028409832748873466543948869808860,310731423892980938812469981,299847992139132936864183006,2515783127634544668126258148063,310728914865500546450600672,310728914126877222213006049,19311191453972050033440985976943330,93912765704170950104222398104538971837345951560420,310731571556935130815673061,305893211514984435713848038,232139881108508578425090791,310729209274782401565831913,232139881108455801866957546,232139881000369410810065643,168167139396458612234195316387071668972,34979134528229899416301,162184964348568713439849489728708555502,51629088944169554110833031539115947832547124168225143821087471,20528215253519584936564141585773296,310731275309975716229034737,305893211316826052109546226,168167139366744419496174810464482505459,162184964348589267983102368794248491764,307103759981406268281598709,162184639830041654480621563963454272249,281713514260855157166191355,232135010050949497161691900,1328614574590972718588245591897030254408447,1328616569487701233505252158358749165138718,162184639830041651381370361614226699044,11151712112845908795969853706225105007651336998,11285538362109143441790098978603085423364289329,75532390465183649606207937196041677602123295794929109660775241,422945898585995049263399831694917604562053803265952000152513196945,2003710194002016743724296324674700803748755,25075208877716595926281813521171073365265393662366390897597516582614566315968321860514,3238451385998725635343483702754112668940964845392747587090741196617410615828405590894721808424578639263049328148706607726428005106093915133058616793284640008931066187133951]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 835247438957519847797533196163894947865084786708352903358302468167787651823809925434770765838465640246392301778910350554415370772318981307117236464127787967371155992402932510409379290477372546543172423242684059973456219160704451875822385950321831653897240649825689128942376610325141148253293529884536895642266550797305363675371913133927956013724384475923088814667753944464321011732791000255648058190242081928558218646639526855600284521301669068495380896598931364887693282341927646152492987391547206944389298778949756283773952880454235854221909260922429774882766560771349097000599256466845392325123168528814952714383350253788899307287689318771534605335549739043448673033488956991077811245404198958707926859280862527277837549839038967330303653569614837130997217682431247034193831930135832426789254201491998382651446964364706765365018671876193566856840951811673980507703239044980715033530108213504557268587999793097087068494716775098087954130345855053474799033301539662300392512383492407268105193112025145786241160978096523418717645039955741011636323492310679030911240877489978945433057085948202097094585195015586445361556079713363841766804724962899324541283757997245693416400753937329029009211758917665316142637779631090421254700898156322752163337919365026140711920863002875530405535137034093763157852085648111619077001432364289120068464922230074543839845790522641244625001822708836713331722124989364075309842311224113049527782245974624391064166093381113237804906099665605111108268063923679070587464820111433020226423805708679435527277499110817938099946991207949941377609127958241085702187970895185781506930446377282789567139831068106423031744700477526616414749000787218180672885793683944980932173579319968860035487853738061101478665566618574307915108327096702237712735663736006883671282244756662542862466502931442212350684484267621854397816013755196853388092030679738261476253984465132889984395447228956373790424667224558060365426109990791361366723737503859220775346765841126822721024065755589177366722764408999417467828462737692454810533915922921244995677361902382097230263953512860966471370352569827413232853610210387263249751521503447536858204917599991429860071672251503204305586704976731290547081969217363042584199080720433091284974945772350953521298830695088700000938216211369306787905186932298271212923134241950801717118362490253705547092656677493916847678370775729270801981861489027571441388869002317460322360361956065673804510906193777741700041891648839460561049720449710658748763861521124560397992964917294796143737336336398719181416759147317017438985430010333774798673669519007597156206416143920570828989071088378391908643532582047881030789753849968444602680918990039258238803091929905142719638554869988211853541423198932994006256634940508510222248034622634590729010672651785505397975711378027094085921090666277751120390046772414690565186290998872461818343800608730820151429042454176649299828742479047200255123078905744977183681128)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [305894244352561382026785850,93912854956186965802526828695297728390710627841288,305893210848275765781345545,162184964378319172034213272031303054604,162183098000440417124458964003361666321,1328619228187190665770298213200332681393428,1361292982525135342608057955099587144332566,51629088944169554110833031538872529168055997176606485533078807,168167139366728703460519820296217179424,2773092081736095763897082098980,29856974740725743968921741038105893,284125314881608709615465766,3109858921414632362676747089191,20528284597506073771228313843414317,232140471170096582067500334,92451130273292455971986576570855997440861612815664,11463960660574719262340600694619663535939958065,9168718792378057743943612610032946,4248712981639218249496684770612,23041728536384761556603573106816310,166169078225778003523379631278706931006,11285516584037741601645410654084225324525040962,1377625205692241538749464027803337894147398,422945496630636987275944194367773230636430062935437501045016540639,310731275904626796955448800,5709649626611084873778293721773074691979425256,1808382973653521469618395995583024419777430442005831335560199619042900815473620479]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 302953978556106759412596486644190269140324143513111682857381042072874386996148842030893870870566685979896944486720601146872286353415319369027969597601279402438088904923851411310394344799647679196943780868933799456913739490737778537471974519972430988131386750987492919617802254227502748978042166057554072916060092766852041968733842001314282563305753275622079507483365778072357419887589484437071465983462534889499144179943168184339776205725712233104220617870239626537516345250942016649366598921917790811856030787746154379406360140196147315683343214470620699971513222219452652353696107707181093701356691720929709213767398117603426910247164369651014522416173892758858226468786311737530013265645320996758494253646655439818810954269539775578690757142300418559896918746191318236272951332623187352629644719059279218440148742054042269471962744491302029365959424691077362661237597164943821914027401869417938749999886290339463549859346819748743523778543436517309749684246668845594056350618393427673585015465407594636572889619074324603450260864569826013730848793270154412218497117930794547279042101508505694707594373718059720120480447112668126059240557360555260087428445460416993520053848248547329763822127639127119662454992510168291868508136794171947688180791289050227384111280850150869488143270856291135817168180882737715055009189726946972937772675915860036628922755395802476670542655463148107297283782682782782364681499897061861554968782168799577574656686388320203378675718304821657740606783001751439148444211042829450209088092170485242606893645595442444001166535412825500186689460480281030737882848222673732391052917469392368030642810715711656090092372366357718771710354024008912026683567220240985539169761730065225176780729743111263683270031423725416631095940719407327169612841019545441676996962509201064817015101811780713682796561419294152907035551457300745717100226721970017704517016900897390491940866117224735526515237119869258818637176671065812279763220445654755918504002777949767423561877888633429077257304670274091364921017429202643551958964600634377387292891402346513354117626451898764298470196211183540064136847616366983947450470449853846654274709108718277204340199466473991255714134200478963088520664847990604245309724446663111439347243866268946743115758049577015698195367541644070140826381776364849268367577576180326217862438552549795837471667022708253046921349801055341013189312836811079767915183734997816647370431883687407699395612493115408360991524393004531111945150585567001630998281646714912931958381200584890008603657389390310760058926634069068165689231676127912618175326293812011579235990987828424953614465078777633917398945027627898263516795077663234218535902515196459430976820442599122094011693010781242575852571061590148416762474999423628122391502996257008127031397112982851274675619060213711548926622962811672)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [232516745730492856810294390385947664222175813802286443904214904548745246848534,27941558641275031874382280567314193866815553693823054828238622514226312766,6302379021505072523295048282050356012437452731453069506176,19797533475160214785915977588946562,3464769508398693148198185222141210979228001370243966296938611068548781,6302379021506009209039230376427409414747944829668421449401,170821376151561765933099530592654898882,664272391084685109956017619599946867586757,33650320221073265669830,93912765704170950509880523927969786864577666791379,162184396332181639475113787487749683156,50825399218750452267242363293791162260488213998804648819177443,26288643225110420755761825526228366412219042572127048182563200870744302034194642417647,93912765704170950104222401737811287920627046856688,2592649583129448395727707032911111506678559581495431501962083506202053723609440598698154576925948852652216513822999885823]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1895211790409891094961352514678826121616234968523115659712813912887114531156540344615475465140931489089689786837179036417812361162495507946176673283300828361575477737010882651412713162647782080056819173668910950154924628435629339652615900329189213781706683423899987073502480832124611897549401053416381310299668854651103412907277160481143574300166140550853524481936585848149323104073200143532408650151253441545407458704665395782222458862617304821868688368286649703614401432290579252168125996737804858158882406701878265459195798555437481874499512733111437389115084592924876809832194390293328637691212201726517546587079349645253818740990319408187843334991047483065241209706655138657798000463398137421712334448060151534942320968275116561412712379690964808268653148783803237095813437637701674985478477757654060139144245888704945036925735919529530502827304709444066813490638361071543096192488780448027825819058934173276380962706026540670797190000876208685528976303453461442060201557443402350486577901435562530959397258059256980272146222818379239727440059383764516306149631861511519568685525084253520357475889382277200151983829328402558752228546392728287161057343175958888093152498786289861724546016938119224060534500022561840642390059686287646846242623956070455762190215954295713551170739665045573661686752212535932474296560065310343193634992178539846025536417282895337945856179480136971104343492298828275874849472472555633424456406685494593703994400566096734556206541182164523200230416957075368272631524208544702134928932589235342387002237638210184855936987386336742322776519939416938360415217929215149799040847231396605565314402452609088267748624962880118197916136753109646384217539311931677096006819820800967067579685448946138434150566339955852101748277554121600357719008904638212479740416100932099289179228478325604063868746573971953859255180047138989635760271413063748288213600753609565455549125540939390781859716224771293241030952933200759018583676306837893785664034810294609918436144284859579048483925244805952338080054867225344308683775498414372139073166069279808796221038722807129585455785785328032641046404081455213878522747033554355583204939217212320737905189001319016215777425930460830205182088442159511031586633867534603085620275185106690813695514925165953417649423343574802569958624629733317404438043005054167412670918566679201246479792955676507108247828319509334467929092009138029542793580461816215662395047633033282921397791850529108402335105268483478039298967738996229480988085963290023202024955611368602863728098051266274246390667404722506551707900161343124391243140440700492564515198950205526407793209807585871576755568621090270626943759319861408421404427602453362448755670145345355523330029082738479988943945693541019747507904869037398129704844507146813512587194895199767531124030178448)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6302379021505072523295046983976130502677903777453717764323,92450862571777317280974442092801688694655650117870,6302379021505072523295046983976093025977495723949301872970,15603934672380189021311822054008810008343464846899928592228711955868972537124473452883,422945496630636987275944139921264402557458097860418791487099025919]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 23767557993128340074852056994536020971814505129418371462952223727051592355577345047877437344912461253462211697953668738967313355086188009061694558069724431422837813532874216859980268794918075460957744464291032213758008053361953647550619827659246398412397298189432476679320084881882621780307695086148483237636742002536981788982257690947843928368086535343671591572349189958967336354692206666623098753566983307864329249650693532349849307561156190315172006798265236869451393752726423335078649961213788581782369879177687623950551848785697700405296179844503983959020042256492758239106642526723888124825449352855144381898334470514177340103250569695515621217559358256471562126214677759410175879293740976640580656924735424817085721536905062227266318136667538070012760782019011325412529247949308369419836340752542009571807072733819410969061133852878148829341699482872615501731745228625178285415873008423460418278756435281972429443975224540467314956882697122415997187173289786334638998707851578156592186337016872700094829859823902468609481142988961746711184607413345363601926729526787863927462129219180508544758339023451100268671296758048101426308322832129877714333567513456423532236479094855780305950242076942002316700829862391246776451899589413041704878962719700643926891367780470229972382514733359872674700054673174223141720313647999604126959253028737430513771812726249505565087708629025867737396468847274040020960210015205293396878772903506231367291346788515923216527200404108121624813099721255245356284836171903888275456816909270683582394461006246994101996059419728598679894058283861207123455097137080746236706615730867498327705357621066689779306821758380610687070334264570541119183773666597306334441916363943109901295283653748483452738326697218508861857212568199332753538408230999371940632584471008259664926556026939726902805268515948573253854394131714848713407175029747222744745266120780555657403408089218152651275628311394176438652780949933317563668749560968295124297411843473208556601591232344935327351633472068892272853385941014459232521952874629865523023446654759037388429239488742309714740998144554203354826843039522352130815209083703461457154372396122189984302483134078863079310346254009952238078234619487247422898549229444154414431080178358961431036785349422141279141538272529674904955079060799635475616537262485374020105878762299080167238615910915803909966682902928761909317120475192349538230448586699624628941424900014893745773526269039485599150360636423229676460284765992152881959157657939792606988064736838764917183105477127841173011813860802070302977946288088220689908227120585638507179432623380692121265026710914856151926293492585782826332075008414865302173632058415587409915074856308884650066998432086707101344010284666045693224428165135901220345588170017145653648236794912)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [757359659198811800651742100410656123921163614379064097,11285516584037579342360115860732337792915356450,11463960657247430432644336149634971262985878307,11463960657247430432644335706264595147615288100,1125496570611628649616803786381251746507487760875535148,7699832329545455566009600212513496034206029872322250095405,76740511681273236386651630025526129160609372577190686830312238,93912765704170950104222398097455404131628323093296,62275151594058842070743603520413237484186010813962040453806898,86981824024540817557201270690158612497964881789329284768119604,769333376648709987364974880364794050771539753446587193,769333376648709987364650351877392016535266492603611962,769333376648568423253789934843190553079113236712700731,510158041858530034243531600039225241470451800588067129383195687740,93912765704192218563461274654525277021276839263037,51629088944169554289244445620355966464808368003346726686341950,3464769509604705994698161834256186113741634400160759088131881506356031,422945496630684881415395013553776813091741794265347047165841554240,11463960657247430432644335705255736051841809217,51629088944169554110833031538872519254857782812490941258971970,422945496630699847192161281999659543342982460936166573989432310595,51629088944169554333845936017417222651399528517869690722106208,3070218249840036750417498553185,10421496534985798134933612197788371383132596281660163636070,1328589981033136986716290551832981931047786,256942081387108106471860594052685512050951605044688734904750431555681725594475,37044521275773773953900,36454928037952054377325,36454639807575902665582,232141947360030813906287471,272041222350294582015572848,310731275310006506849581937,769333376648568429235397243605894128231413690028440434,310730538016849450333944691,51629088944182708071622033902854213581743372510842934306716532,10884048715315380482054886146609608006461045621,927948316984587599626554960632016094126023064203475831,16771870052986848774474516151159475759034973048,769333376648568423253789885214354670574257024734772089,769333376648568423253789885290517144928046440493529978,769333376648568423253789885290517144928064032679574395,769333376648568423253789885242160111999330689313651580,769333376648568423253789885214353489712380743235910525,769333376648568423253789885214354670646332210958744446,93912765704170950104222398097455332032249890454399,769333376648568423253789885290521720225017262123170688,769333376648568423253789885290522015444980035513924481,93912765704170950104222398097454989743285047180163,93912765704170950104222398097454989743285047442308,769333376648568423253789885290521720152959668085242757,93912765704170950104222398097454989734488417352582,467374923368166685526122080869181240793316283166011734859002035079,2794064045863695603378576489251315623698128785721399896522077493971724715189779336,628634369985644877657309060759804511572594392864290513842617629577,63078620616186873387545307171130882547845556495519973133695882,62275151594057378249774326124960291343064140715575379453852555,3464769508398178199764534260278064342071075596923559961109395109886861,510158041858518042622151279615670082273181140755111940018915818382,76737593992388290729651984956030814255800233048277351771585424,679645011262602264964113105419077184266599521212107598398325734289,516740060087802866790771156345899484273308669186037474634631035795,7700026930686874192815589254288367692580679676930324085652,28383391812797875812471064660197903098221619264703671661372163214226897814,628634369985644877657309060759804511572605272163649410362803927959,3464769508398178199764534260278068329186828656926563437299919739468696,3464769508398178199764534260278064343044631257898249575408336494017433,3464769508398178199764534260278064340529285648457810029267572293942170,579269233266008696392659985283083996125980110213316599191157259163,422945496630636987275944123559129386081850082132465932389529336732,86178355002409858598461012248534728528850005492524723911375773,422945496630636987275944123569100137840189045625348789283320675230,769333376648568423253789885320748702530063932020669343,769333376648568423253789885320748702530063932020669344,467374923368166685526122080869178969123809667222249544633098484641,31365000169324720028303295172446961916957404598698652655345244897125383074,510158041858518042622151279615674706682385067667296545131008211875,20528215209993532487452098643901348,1361291652080036498548589014460705500314538,11285505689019825034238516254426524452015586222,166173297392877715749373352952719227823,6302379021506722832885583356288668076173224312948501953458,422945496630636987275944123569099650943516313475650021058423864247,1045427858643557061631599189853453708049336,422945496630768703286049584660572880067525801216680817839565618175]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 13744201399955095185636442843218807675280268705505971027461084827744583821689875369527647419756444971035079492839996458775076761162780959972647505233098376750963097713162153101144064365658191617784296495997454826621538947297610766020164013519848881856032787245667180190521063344405235076436223061884621657561297333882689087445027635749061336894319524576841157874664040045718558772363402336171910051647585347037970753475457963526430187147910335765367821460794021394874838224347289457207131070639103853898701032444033346079529484360030129723994405305507302484248289366041181363172611424207113183214929628568129950209181808170076374857390819361394782667151631202394422637231636624545505796980052972486206138617161354176945781798787730081227662237471870773465717625080725687414580526738423130488881579526913732424136958764571192310768633552586312845741997344949106609368943162022935983299160470926269329530541669163876041252185448260056208599981186058838159552905613997371686070011793670544625187680413916298904386908038506567208170891327884868861905700221066834754263783430853710856094588307778242631505369890925496597637953303401795965799059891053492013966301828002483785545589542833856625675330543159458733108825138410797086430064667281131759357909883007767538359047904637061443408476252527326232827613509473310563424189769088528754479517101519250370953316083825201995146457563030078886108648985539937901926938651926224669901268233516192259172594432158032445261505792270244558629633869100749880816691251771008527684388364127209046899992386338589984374826863680850103823063416058345548983815089963360603022729850472288106336727220942409215452646576319018695915252648836600600192920669798158526121202969179731683595567986067940523803857953565456804002571697992818246032258136751895305009642168767467938215838443872181605262027988086591498134531398459730638371482723733457630341140671318033599876463341642547155004921624825060032652119790553266785329493998976242816494922035794267547773366802851868926934310621726758472247980488382294945464591303211126152631377064403559039858608777948464925506543374236933457201981915762330772325062743402769784661219919485457063325504766724145293993511979183830530642382361403363363157828482975785285068187043465916927421270924435735336260095710083855697076221249241443301162909468770027115690854046029457976763523695257999651376909437651684051554589374349444776351386035223256283371558823589691962049033397781912470764207803584258539886428395175863477637619905450884630518007088752043871680009247992726554247255562423802103791635867259515395381333979241640803128445994087844969232319879867959828764083050680198532680169084194109876933036068233734266337431019676661218155511072702742499718134136805855947676190085922493885402973375997622144604822765854649527480705635167123902991707663947671624597710200127209662117531138083458302917102436920304954028119192547041480083271250903004444321295222236893853406056041634356971163605666432242535942868707118034429096952917955292954100907751268788126619387032103170733667125231721386318384458549962778409240162079345454959308591195156902750473012872959938107887659822123509032)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2416735827411846400026222410756,467374923368166685526122080869181240793317492091831342890301832212,467374923368166685526122080869178969123809667222249544634440268866,11463960657247430432644335706120479959539432533,769333376648568423253789974457266054124569494234774813,769333376648682764775296676800308009113704165414976801,3723877189608053106897246240060,93912765704200860249255319730199123607542094019943,93912765704195543337272180066707508379300972641707,162181394238417211275461966979797925293,93912765704184907809533976431412547100253656890838,93912765704192884881280610234961700765180411952617,11463960657247430432644335706246580749105806826,127827432791659871632014329168689452738601756505356637228079564655498621664960557312032255]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 89209553540099624283499000848084882080558990137148457884262683512231627000011263551564699406194691578420927716338478413677522991607853444593936779228673304621543609626041330377450954335175976668279632505741906578529592456371539623565692628409112092778410097932137316324921045216043500132868078583599409588244913715067931844410897215979293964634485040954269439832469887538656275706968771351207399334652086552192271402495324921114070994463006925257775392308800832738829412496961147554045374208584162201159410743902964300830332180340169589189471753833412944054615058477638491523296940749058850253514945074215206059827088408337895879203670901035434169813610449623551376062662968733881431578778240025443986912047126849584679860230109192460233150048880227616250767563368640627220106388821492073672011149588882669280252126656071521629670386475993779435102315941591864844131673822005565133311861780777432481727540396847231372104305950006708014441085143509106827588534653143920474604582296908765067411172909357870695072610379215335987094426473202579042480939215017626462475192093366610827254566304619531566811685104617211788919485575380547636142253312425770502577377511813472099042041207511999997657787710654352693657097671525292154831529626936451863886010207564631398662433734180071770226928704281053645424132325413163108652967805152752115010734052043766898200599616181516778672011165681556868688172779760365154654685010803240620413125786377542970845056082275840045758777425938279108483922018107920207175783583962667056436949381304893992504545087320522202105185678008443209647581961776876024563221002177729041438234314911866928961258045264622412012496937809950683965645008787651619738056827143766398112381629541713451807100841355559811505204465244200129934162912863431104826129271348724192570012682972846150990452196134685556776249256774858094496379630991210092491738272887122239195344811785962715499979158923946465101822434418657074321300287548966582145461915246249399458114214804441233169829612358403118591963886107456673255775243683983998019211707807988953942102282506892671950409055647608611789885758245350485903467146503037707324606194188520448462766777526310129184497942380491244795453762879984370997651033043957663475516593421738916796330887481185743729640379600302769776632607795990493513040633210972981182990105594983818423361779437851922434392883865055017338046253419535167822760411493675727781509613191837420918788159783748368095513092822953410646339238237064764449977226284983246006871385364417953996754143878615012820148120514982212052008790183319174333952751632864928673197663834683477067266858701991363345424113484381305940588402967760077446292520448270405965589756126736175641209463765176630592222037098890075304314752508655220428217892290876610764805358039360600698705325682271634432739881226837454205976789671673874582394589324710020976652495883773)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11463960657249134254087458205227576426079632908,93912765704170950104222398106900155107368076492361,25802976002053987989256491460648078284180708507186522257824986139258243022361377816150,93912765704170950104222398106900659525919504776864,6302379021505072523295046740309819968908382226522231717656,2416691097154466779791828467509,769333376648568423253789885273592183201235654868385595,137389718092239825392676243452971667312275279855422,1536052953588994136347428713660079927936691012991468941889654036488076690564601664513488863054,1904777181023766107388010182216424367940754550726918092635549461630154402603089871,42691825984373806765349153807910343969663768595291553665451972485039150185353186019870140080283144505969541824498,1047162329429255432707505976993630118540311154901575102879987848239117744555467221584176365567]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 14549593628181524236339449497749177076376921927194406005026232835426451036014597058529295774893349949299973230295048928841152277463089710805445133015158503925737068924458897937864746799708973636341155404015824562870356085083263024509168558432257901508375360253291622364846168834737537424557122101835674271094476459753058880634243804584417947172857002437919904686280776115363588474904639398533018622544370609710658563976528371414301342184298660236414655042704879232794163399593015111012747968677884479539598117902440165466445749031678524739615840472773102460305566075876299134832046949997952858492723927312234373729005009961281273814590240611146524272101053646355864974901811805807369069120651147112456685402397003454819616273359877332701724648616499157679033361085759719007018050876948771748548947524470684447566267520114214990675943285699734386674910892218913258132430575582693110825415260833888711170686312716327606776387724711854826449065080991459865236316451112456721607759979595577102679845283973817925890959686145295263855860333035610401076461263583198411277741250635444034141661229525598789554412442106891999671142043244000860543381707820271170354836833412933629290343008918231560184149362551759795349114591615821928314213340205825551509457917070584850384724921020572860177247180108803091488497011407585230413524270387623452720970648011522105013869463334694695397658132546739082105591233526452105932676928939682051287979047546205598802838114492737155792456703309871927830048879813322526720930155314347064218364831771102554206552648470215614543771073622189770503914328293318957129106860455056006859894985127873786028391952463357919811924880132432547522893346855079969810669577830829011154116513167927335081456154989710626390433598230533883456192951557665357618495297376710605630903565112551553874341799203573480904093240253846564358105834441245698635666120405305240629767546430707206332756315533344302910309791679499016488493971552233805202171914400464782992017185748518175200151024037258241469079031830701655799061733368747290451362584664501814463397567471846910884632670327406846166658563063774008193656230784347743375326388152552089430588914916205033633516460858547896482742061258493598174647886436732407361314845880317654595753854569718570856002231584011123455787226294233432016068296540590265165683224133275359103138968887807015555558965301847936007752681944036625742983627923870437458452967320133394038916834641799016133434352455790285516100551874622955806368811842632191516945881747738324042890148035902715250252989753394743733261647991233585407641698463791491180924607880597955154988660981384133370860426091931138705203110282563520656059851094893569476356753069010782266003866274329569018486097926174378017197869884130781305920075607782927057542006548347879753374125627499314889353676963925267594775950468)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1399409259917899222734904260895475592249534]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 191 s24 16384 (Replay.Compact.unpack 191 16384 4573575203753299537022077270338148987925806505790176632676831553116240547369325296135936339045222237940817877098397748452752106593701035879151911743456223463373944595185869943744482559445782911129918605334640410172130527747062706508109891426062599099560706393950580391047489604965628806653044477252992110091253488039744167137981310676432460740266433855795372627761012646181169595592420239302405495726512234385918575505862201562557061160106730173707598046451486695108902330149970694247710274316244962308201565402400326545379410335876266592781864792826749778729445976991420621344460999514932887750102546140563799299366727714903565275635923232802154627842143992898269578817615043981281153975567538860626635529755956678935334035214178989360867015904669792367388571267002684355512410712992640928033199135535981719912155651843575378035607736428671940891301918473004140392605031864417141733048764305319026203214654104911941121037195599468018944591706396732403187171766710912478117579229368581265383666769989373)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 246086459182333369430647972612196910833771078094594507060444594029135472361472 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16574
  rw [show get s25 16574 = 246086459182333369430647972612196910833771078094594507060444594029135472361472 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have bit9 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (246086459182333369430647972612196910833771078094594507060444594029135472361472 : Nat).testBit i → i=29 ∨ i=40 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=244 ∨ i=253 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (246086459182333369430647972612196910833771078094594507060444594029135472361472 : Nat) < 2^k := lt_of_lt_of_le (show (246086459182333369430647972612196910833771078094594507060444594029135472361472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (246086459182333369430647972612196910833771078094594507060444594029135472361472 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=244 ∨ i.val=253 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
