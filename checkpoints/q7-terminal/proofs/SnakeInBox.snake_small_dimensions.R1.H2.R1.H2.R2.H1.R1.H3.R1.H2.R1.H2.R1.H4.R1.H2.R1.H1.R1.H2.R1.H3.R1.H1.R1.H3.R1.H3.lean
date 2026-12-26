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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 58638879653990817760051331)) (.fork (leaf 108311090339971) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 79791760605869319544422404)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261243017)))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 95117487743109) (leaf 112711552835717))) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980775231620) (leaf 25840603766799)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46731190509587) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 99516071190675) (.fork (leaf 99516071190661) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 84628054252200188107210772)) (.fork (leaf 84122774184073) (.fork (leaf 119307280490633) (leaf 119307817394313)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 52228882915351) (.fork (leaf 105014031999119) (leaf 8191075032088930599054)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629)))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777233)) (.fork (leaf 53328528744465) (.fork (leaf 87046201075363972919787536) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371))) (.fork (leaf 91820295217283) (.fork (leaf 94019452690563) (leaf 8338730055520019054755)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357404677) (.fork (leaf 88253503491431971867082756) (leaf 95119098552483)))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (.fork (leaf 99517413531813) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (.fork (leaf 1368103) (leaf 30239724199971)))) (.fork (.fork (leaf 56628540137507) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 8486322024707295297670) (leaf 97318121824393)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58826892337187) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 102815948431523))) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 8633913991695749628042)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739125925) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 105015240155303)))) (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695672337) (.fork (leaf 91882494649641645491159056) (leaf 97318524526761)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849705) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030800529) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437907)))) (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (.fork (leaf 31339772796967) (leaf 31339772796951)))) (.fork (.fork (leaf 34638441930775) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 101716973658265)))) (.fork (.fork (leaf 1531963) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511)))) (.fork (.fork (leaf 69823216705591) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 105015911243935)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548590) (leaf 9371810785588483047582)))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 15503909063) (.fork (leaf 69521130762156212991049862) (leaf 44535120453641)))) (.fork (.fork (leaf 57730333745223) (leaf 110514274869385)) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 74)))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 13758980235)))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 62128917192721) (leaf 132506252353681)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133605361377491)) (.fork (leaf 1744981) (.fork (leaf 48933972369477) (leaf 48933972369429))))) (.fork (.fork (.fork (leaf 46734814781461) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 8117540287063797563540))) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855)))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441649815) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509721) (leaf 123709622395033)))) (.fork (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 52232909840411))) (.fork (leaf 104576584825608357357961242) (.fork (leaf 121510733373595) (leaf 9224371956933029675162)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 123709890978005) (leaf 1826911))))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 52232909938719) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 1843297)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490653) (.fork (leaf 141302345474209) (leaf 8302034753247350751392))))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606032564387) (leaf 133606166782115)))) (.fork (.fork (leaf 57731139018789) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808365639) (leaf 61029808136231)))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 9150666052579048063176)) (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 1941613)))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 132507057823917))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 62129856929895) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438324327) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)) (.fork (leaf 140203907735727) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 141303419347177)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846315747)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 136905641320629) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (leaf 65428660084791) (.fork (leaf 140204310421735) (leaf 140204310421719)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 70926621024313)) (.fork (leaf 70926620893241) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (.fork (leaf 67627683373115) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358904033)))))) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (.fork (leaf 9482761497348356702400) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443))))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3211529))) (.fork (leaf 3440913) (.fork (leaf 3457297) (leaf 3358995)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490067) (leaf 3211543)) (.fork (leaf 3227927) (.fork (leaf 3326231) (leaf 3490073)))) (.fork (.fork (leaf 3522841) (leaf 3277083)) (.fork (leaf 3375389) (.fork (leaf 3440925) (leaf 3490077))))) (.fork (.fork (.fork (leaf 3522845) (leaf 3326241)) (.fork (leaf 3359011) (.fork (leaf 3309861) (leaf 3227943)))) (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3440941)))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3326257)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3342663))) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3195219)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3539285)))) (.fork (.fork (leaf 3359063) (leaf 3424599)) (.fork (leaf 3178841) (.fork (leaf 3359067) (leaf 3244383))))) (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457383) (leaf 3178857)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (.fork (leaf 3424627) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3539321)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823))))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 11678081070) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 105562780467216) (leaf 105563317338136))) (.fork (leaf 105563719991326) (.fork (leaf 105564391079976) (leaf 105564659515436)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (.fork (leaf 105564793733166) (leaf 105565330604086)))) (.fork (.fork (leaf 139650191573046) (leaf 105565599039546)) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 138553766936676)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.upC 26 0 [27, 24, 18] (by decide)),(m.upC 26 0 [27, 24, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 0 [27, 30, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 42, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 0 [63, 43, 27] (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 3 1 (by decide))⟩⟩,⟨(m.bitC 7 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 15 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 23 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 40 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 50 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374274,43759341571,39464439812,43759407109,59379802542092,94567933251598,94568470122511,367281180872720,376077810765841,62015639571,178140479787029,230921334984726,442056560644119,512430675628056,512426378563609,28725121050,58794086429,63089512479,239718501879843,521224621297700,459650894303269,521223547293734,521227842523175,486039173369896,521223545458729,25503961131,29798928429,208931102887983,195736424386608,208930563919921,477245765029938,208932176760883,208931637792820,486042931925045,244119770468406,230925091967031,244119233466424,244119231500345,525629111111738,512434432610363,525628572143676,239722258862141,244120305373246,33021399103,31410196544,31409672257,31408623682,33021464643,31946543173,33020809287,33020285000,33019236425,26577834058,26576785483,22281818188,66311589966,67385331791,65774129232,65773604945,65772556370,67384741971,67383169108,274910391472213,266113224183894,266113223659607,274909317206104,274909316681817,257312835670106,547622563254363,538822176313436,538822175264861,538817880297566,279308438048863,266113759547488,279307900653665,279307900129378,279307899080803,261711418069092,261707123101797,560817240772711,279309511921768,274910928015465,274910927491178,274910926442603,279308974526572,279308972953709,270504289996910,560818314645615,560818313597040,552017925607537,552013630640242,30507002302834934255472677865918581,3723878398533908715133967536247,6174249087,36780085378,38390698116,40538181766,44833149064,11543089292,129757137703061,120959970414742,120959969890455,129756062912664,411265941475481,398071264546970,398071264022683,411265404080284,411265403555997,191337842970784,200133935992993,186939257491618,472847183614115,481643276636324,481643813507237,226526510551206,235322603573415,222127925072040,503637265715369,508035312226474,2525699939344351588937154498731,110874169517,2079954478262363281442927644848,111947911346,110876397748,114094936245,28558900489821163078034899138744503,473913975381508598435877048,494455678061052546466844858,2297839181240535331792960917691,2139382855178826834701491671228,116241895613,2060145021258005580073207730367,2228553225847193157073919119553,102823137477,84567363783,116242747593,102286266570,113023684811,102284234956,110874038477,101210362062,113021522128,83086161844304760700203810415336296659,478750269027835068952154324,484784271504135513069195478,3723878398533872666537954611415,3070237586602510439716137668824,113022505178,296214573023718399950852315,3783299521305122794240196153564,3367337156862788469287586762976,67797605706495997883648211980384342245,3070244840157428127491185905894,102283776231,83086648552810605844948581005076336875,696981374102704108421036125896660724355309,85080896402656397139494066357909393649,102823268596,461828407236833154376339702,111948763386,111950074113,3783299521305122734857978089732,3525801946881099906468214345989,3525797111177821447951515521286,4169529558678970041954773569800,284125610047548079492993290,3723878399419406515654096589067,3070237586602492414317411733778,696982703330798953933988280747377105998103,25151356598886822673028006196384025,308312391481982579375968538,70456386216624323759461067773664432414,23041728506159402222755218484400415,115170382112,3367340786149004507199608328481,30992789678531565930422283925426466,3109892780192018727675566035235,479958604479581744309408039,70457359891139638563532955323616923947,3733781919438559667073520111919,114097164594,37635771961429442105653,2426589782210301132398693355830,3723877189608053071699988222263,27585315141253940271372237661835577,3723878398533908688737902825788,116242878781,3763492480676610742045980365119,3080101211478870072072065388864,84566511938,28558900509164714133691705498046788,3783299521305122776637540634951,102283252040,25475914764209097614608468057952587,249905248999747463862172501622948335950,85080734083956028483959120700346536274,3367345621852282965716307153235,3763492480381408725488492253525,22717170333585490824875045145940310,3763492480381300654490599133527,3763492480381408776077034000728,374776154674522877107835226,67798417171261757632956485501488140638,296214573023718365855388003,3723878398533818651929728487782,114094018919,302259497341767517918794088,241814238730091270764695913,109799772522,461828554846790343225610603,116241764716,296221657438239394580533614,111949287792,454574557099129818909020531,3624823851101936661010415194484,3466348180898822679940456747383,3723878399124258614864468775290,3783299521305122770042350178683,70456386216624325530816945786311741823,296219295966732399233601920,29856974723800339718409370964758913,37192743713720954687878,28337117550869238256009,4576057476125528459,127895220419994674564521869248765150071068923040140,3773371812585659403318149386637,16772098722737419833344466591986353492928369038,32321614270791040504208,696981373615698460698393135481845781008786,232139437269527187454071188,3763492480381300700669818605973,696982703574187872805471228394173193687446,3109852876342722328979213029784,3763492480676610709047746138521,470287197922664710911758747,459410703171527897864081821,10304702164986902995967419068748191,680637185043761743939122031412482794525088,30507259758095331026126583596061089,3773395998924588214418801168802,374785156793719442012574116,2377133843235266664079709704614,308312538371322039957983655,278084522940520851268702632,2387030107042468368978693591467,3763492480381408751883483222445,30108185147923100733870,32173968282603196322223,34535655966782998516144,33945288098829181194673,30107896891158669955506,360275537912893099765469619,340930363831959589640278452,442483380261475680100225461,336094069753274360757031350,319167042423477278177628599,355439244338615427194229176,423138205676134613663027641,308303831273901293110202810,253902021312832249476518331,1257898213499540007081870234044,1257898213499503969488221245885,3763491271455481050856539722174,3723878398533908730530352501183,3109856503562975099229216084416,236630168396478300677392952305434890689,67796956609947007405797159546214552002,10385831787687244639828752843968969,493256788495342665231176138,493257378863210619048628683,4090253029095270880087980478925,4090272371908672979719595069903,4090296556919147956344774660561,4090301392622498481251604566483,4090301396164705704361229619669,4209138803052015969734732485079,4248709354123799555275068379609,113023029722,4169524719433412293938318610908,105504936413,475112864947218479671546335,475123491568991181428036065,475121130313705348586344931,106578022884,106578547173,484794307758040261008232935,484794898125908214825685481,489619974782594029768020459,109799576044,109799248365,109800100334,282920816586847326348251631,282920816586847324200767984,282920816586847320442671601,282920816586847328495735282,282920816586847322590155251,282920816586847323127026164,282920816586847330643218933,282920816586847320979542518,2317687329479453339226283119095,34536232493511633539576,30255578934535570723321,34682797512225863111162,28337333750042583896573,232139437828147286902837759]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 917433555177532322582280418809028913148386996364715977177346001980017188827084715659196803107923072796774615853174723659303185382342436538078125494559502462740836383571642339197668754915455479239227074604391063865739997851104896635234550491906510186761890202132273235874556444348008344062510749910249959766824936327625684244863790379168721550709713861210755964873217356313940413617529111623309639502063936221747204082062282646732730756026287802015453905910617432326462394646258148170701359323129383515349590596045448773777867858053726613330635911177653867031464225154619876414302522637835514100407524083527728743008016856506849424957901109441638163770068640624212629305840483279590318656204511228979321011582902906797360488557298368613709370948680326469647469404079629003660522028340549699495366891386472613170430376638946717167162347415499584396878663789122311005620931690936164227013216191372805480329443442354998708281559292018251525178315235430500843744174621405031800395145627802151866164599690142969110593398340736144836573108104374332096016207105367656363707226233056095594733689698473286231093628475917031024107064410239527010981598055827382659143823966322019420798003218640762762721430178877279410262039094133760842111166056546554184282320950199841776312731974713591635038439144703528506199209417848306326069939729276573267059891503152288573470751475228187644794937786962352483287772900657392601243543320975136477751405627879142189658817107490306414526862241113446301857070486171884495921844694157862621904715676259375614281223426440201377844955459384835558092592286037170851659984781253414133970173380334101747312504897397365253138293110115986914145102296294952727290895043418400282205601391368773218660907210993464287524034808885662013436317504430604831571055064061439464887506718082430048703144949577556047384791855865869301228658118614277249393014454758521955483715678907376730516554840022958885685514905835036707980431333961176081492371266664101439240348436647281756649241273311412282319654784311600512963378197747310708867318428075151586146251959805284647999677315354662008399489080090195668462325016751053240563785124022196418415014692577661665066262968629650835690648183309374676008945406911450712920821863885961798109284326911020030003282447738582702458206360231851975191188776065465619845450242281812129267822019091411499626677978611390183971143272335571389059322645723190375148750314412818752275893211958733941115669715913825890156120391841114427604561853846132474101937822723446823338544604478805695290875351038499617122787727117746299597147000682709417693924143880668740164790800952464456971089623633127739983278182156094536751953762476407749378102818148626136655065395287441879776949354861979435324668225143329520068864847565521989491948007271755652870553969781592665675269542828112720098625647444559804750364589365278847290541348253419539993717174859577863578882211364874719663830404152196319691727272946401909546686700970271164469788192759980599280582878873693520499027830191899236717315300537777937243903894215882566481366059972750318280867827461615773796237632375054832904734421740693250864809715205487901738910484049754058340476975582590647090843971737759737456184972204991418872128886487156117226823940224476159733251431769024470253028707535206904819142632969287171681657437853103896589647523413752177307704613940861851686647806784112302647726027465399978378720354661362767011569009574373512274968823074928424153158197150027792587123733786527483520032531811566716686396356354403113270493231779298541571439533556045378708895425453779247824317161499144046942335905091614834750846358382064497617400328933481580912457992186272027128807818394216400341516819990459456532074467336925930873430027934162659861754136373572751880609467919896442981406991499925096696166906285820045195547991295910526341299909077991079579949953492488596586321321666755001889771055797703904456618430726253291972502111168091066596052366737147699109038667035024148539239587686016061677960351427830670262138321308347458805988773079036997784798472952644818076773100672181044507812619978886098176128135859760100344867193458199744661612634274890027752144218826624763470567926866336728684074421994264166589424864728205270720121984260580478317418338120766175966328740429431339114000388457474)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [28337333719256258318848,423138205676125801732084225,1267804147680352996499180032515,3723869934872273547237672063493,232140618563834795087663625,18662045397050226498220725339427339,2317670402747001198388252250636,3763566225299181169420174004750,2228560484715800079741590737423,232141208373131048906035731,155537688445777277531608459808732090901,664272391165903886098524722651838063972887,27156778182317086839325,222468326869541567297983015,308312391481982578569744936,3733781919438559667073521160748,264782796933714012697236014,308303831273901288814613039,2238410805652363463629657444912,3367337156862788462685952021049,3763492480676610673863373525564,236611995357477056886497665548647240254,3842681951956134581177951195712,28337567983399742739011,286549955535177423356170824,32616654085183168975433,3109858921414632362678089486924,36159455873592551543378,291386101481450518387626580,18661936420845493481562829450383957,696981373615698460698393135481845244039766,286549217611371284277498456,15578742729772703643040896451088988,11240887867063642683024573263847597223783633508,3109856503562993133419739550309,3783299521305176813237878624870,28042438110221288936040,1361289658887129440048280389664088835232366,14929656121781454110424799922885233,67797605706495997293460516603259196020,2297859734160186512993977930359,461828554846816746537980537,304684728399169200084914812,2287990063768852693607158780542,10304702164990592849198520632840836,37634727000958949560969,10304672454430092956116870290117262,2278081712621519810338830160534,2426592200652344295793959735960,374785156793719442013098651,10142413177601617588666006243119775,85080734054267234995057582657896977057,2337456890013122232409830593189,276871169560019785146929830,33507352820396630084758815147397799,3070233959825051595825124315816,422248705954475,91545703088,285334093019179959473771190,3070166259093691409269766525623,374785747035484401603121848,74445774203715786664649797383481397949,284125314881608709078586046,550804898609266247932789832295062168526313796029452996,34805427028982903952681496392340165,3070196483124643542324197757643,34978125583382422360780,33060384707474399072975,30831481242412103922122629107847888,2268149173217337386396398392025,243021246520722781740602078,308312391481989175639511775,4090301392622498481252409873122,3109856503120181183866148917988,22717170333585490806856248589947626,34156845574283226654767691946824428,1372183347169914212205417025366889337885433,273244834714931881091109637,304685908918776304995668744,307104351286161486278300427,680645826161727554313344410589044968657677,1901671767873459075158502282001,442483380261466868974719762,308303831273890294772241171,454574999820961199659193108,379621155166037737070301973,291384329711228145885451032,499298908349725261288805145,3723869935610413561351290262298,3367348035571725408464978875164,3723878398533908750318340182813,3763488853161210071018967536415,10142403270453049909069244167623457,85080896432395979681468193672747455268,252582202588480234453816423091140694821,85080734083947566003203784101304636198,249922448552422045979533735536020296487,169496854308714830139764693340192052008,10928388838943364837103449994811411420678886185,15612209523925131172426983630989572082039034666,23041728506159402204740819974918955,226095842306254599969641260,284121477454383237738664754,696982703574088819461061451322748981089075,3070244840157428127491186430772,927965128758554053046877837863546392833130854178591542,430393531643407235837727545,156867889997223168684656622728185385787,374785747035486605189780285,461828554846755158048346943,144236816255699510408233278015553934146,2525695107773648283055474545475,3783299521305050719057461842757,1842265156787323341012868404038,3763488851832612035582506210120,232139437521728770345243465,15578683297769009288208008463946571,379621450331966117467984716,2387025266911683102404143878989,299841940742280050640720718,206050461398655715811387715161016570704,2030447760270347919835995935575,2426589782210301152194198115160,3763488853161210035821708481369,1257898213499792219662293144411,459410260377623521054331741,2347411190672353560825658610526,28558900518836120726630940724335456,4090275999424091667344141685602,253902021709162212166832995,291385953727318742602650469,222465965398034580274713446,1916655063575693999298098441904903649039208,10304583310648117730904779124872042,139579116047406914187329197901857014482057622164331,3109815400085126236027799638893,374793864827864733374976879,493255903213783105795986288,16632625756962519112487580998898545,3525789855851890215112350798708,8564063334952213800136677870360157295491617655,33183923690242615170442493933327226,1109328481019049873395005068158,1045415228786829455761797949068030960079743,1045415228137732917650324074786775141323648,82962884726381081770431831518869366339717467523895843103052674,3892315606715947087957032309635,3971543769230211425550576259972,4040868417629307667988055331718,3922026173857911161597739406215,3971543775429326372593704375176,3892315612915062035000160424841,4050771931744475763144120210314,1260188561508044655911585185355918483312165798616961932,31885849523972140216861078991049613,8564041564191484836883591034997231456145347470,1045417887567339584087673761923824240169871,127614975214273275823576868114226680720,15577999904083731588509743625507729,1045417888541014099398050326985730058032018,1045415228705749342203498732358870035993491,4044307957438538487271718864055841860886604652910387913690598044996500,8564166793420803048093654938728425091928101781,70157743585575706889937388064100583965797365519254,8564177683784798918624673400602329491743904663,3723877189607782855722345993112,3367337155829698736953710187418,2426589781767363101847550333851,1388479678179248478311899987806571508798366,156864482255269084122517870610877518755,5082265909347024374152627209138324537634472522453344726145255182898097,253898125888145605391393394132514771891,642511599809138600658772494793726065513396,411052931922660649335395253,1045389970696165077883289251254232043099063,232140618005263095088976824,1822439979614915722181572039609,4040782583748739252703300096955,3549170796561994684,3070215825937757376390993777598,1017742977359174497359061725482584700300035361186452417,296219591114641966700991427,85080734143412214383964900943617299397,1388479678179248478313523301285057949340614,276870284008211258962711497,302264663042668083249222602,85080734143412216745436372754591617998,419654286673402662659422997777343417451412620225305508248195863550,290170533230540537913676799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1686691881719651974199979254582731074361130552858343954971941636514511848211846982386179723703139402950407417619192616564757310894073918458954328918411003602172795577629589328980932559570047969917398670968804365409879810781644051799656871081381288229893864256882117014785185427064912495955781643929754070302005254898024122375220790694096951745330104660932556380447067179811985844695225859674425420909177952678416872861199486812628627165180307176114179311835674107628996421827401929863217179920074320967443056556749915328168096703654046258322895198805690660235717958208109769534955728210801489914808249902146007946594809170223331640989865595566421314754028604311471744171085594664152297725387591999262909427390009743498911710373969219995931232988023033074461232177506292292400578503484079285394865076181092018766600963930749630833282265512409176217541117485147495392994957018716866340679342326106967579574912040320129402404792855724932094111176662443987367693101943479385563128697845710804953496583861491031713760660425271031404020981980821128989480303024851995621608579969618852779217386750494628948936375995907232831527829462696437984600742869195557756383462139003910290274194074944690498431105068226432278006480474390956596796268753436700567418464630841447723610177838094042951786947636586473320582593353717202558223501872416969045710677878801806632754168440414202797812108011659429784248167381266571282430809192770854092809134880653984956108597724190089733689753303792737968323851750879486756967400038142182610627127755636560619337174520315692205684801279286416346914563279413379674019644842201240462551716738526835056452127911539807837277974857927577347755669469903267658009355419090412680836068919558482110985160852589761999563222885735209643769944420908753711394438482159874860658218696525220530682543212779155009563991152507196065959871867445152614610843062838745276820194120746900671147275963509433535808034887968491495101579804704903972151445317858800971760727741306415320693537638883723354625145278381484952615415579229334676904694599869324192118931584784135787382655865845617764771672796812160670661689214058467839287437767544651071708937229698613556380241353794351549256532441877159253554989780232205781880522870787849683689627640074663560597667954994368651211924655759667784036573316410111211622703353132302534543584073336971290010368960623992229310913986254303262009571823977734508231670160841717906462942941628548688988967884470568182524232988323087888438128201165877459219470219934503670256211682663231788336548063813289240255475628068972196006491772479348187119157360268325084032064351084737022741143123748526896552360472130052709754046526263094065424875182359025245352543854998297484877609747511232637995944055951213723962498700732052235915443480712229382890184427708641826251117667405472962361721029054873076201616556471740205072474488535786043245774716866124066295351409111868945881320091365322202872349863119059849778555791438552888106780545885104223067399625466535565436155993913840975679597109389203690692570372812578518980572135712180973399580948814296671729454951893087279282052691525770838535790525696142748521972494458182378203276763693974606106794844035923314508958906141431863088758737486620844075950427055187965845455491528376625289656667045165239327705339764474264823818959039697604275535459064507876515321702361501082958579517176313837279674412376683511489910195564791665096085858403599889727424766828400612170555464164413131251014539888378771114243065429196377233477025925260900855012396721505102041137267120721842182360220493753275777618273729808366757029704549616259493315361516053908646545691273717385060473711460502793494404940079416208349474460479240244350427259472504735992296574671142706165781513097781786351340995995099421080832197136)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381300654490329715714,2047301565404532707468162248500297974125615,25561298513921141591226034499226345599519724564224961752010604247433493861637636166742,1045469734842942948971585672382090871575668,296213539555630932898190457,11374425522979302758621437750757338604854318203,2297839180797813474023931679870,252580904543996712395385896879654737027,20689959498928633422456391489885316,1822452069758609631605758137477,504140220032987095787771015,3763492480381408787072150279304,16771679490208831863001073639995902739199497356,6302376028717235844488932812099057818921218377347438122126,2248670961509874850176664857702510758204576,1901694739825431200315106923683,10437957563500938634875379638372744106080212134,296220033836499735730230439,3783299521305122723869572928684,4708200486886075263484637953751858980217136806171339068599,422945295788033086045578908743670057037952295916655079044242379966,310731423965038532850652351,459410260377588336681718977,10526997207429467880465131249464035163890521284,2763314297086795224292159132869,16530282385046878000341,25475944474770040463735069931803862,85080896432356078045114555475004658906,280455170012048092291210907096286087656578205277628030794159781891156004246789,1904776276509090017687213017258377021586448273611529599949910488200065800586827192,2069079636887472777594069253579283742234043,9220256516530133904532998347753951057823971447935562945999,1904778086533641788494495004760946080825538552336168342398896318626360048021837308,93181658040920532654108877094595628917733311124991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 204233075160692252379478368221452814772148977368577797538144808298740414464099431097108528151318638440398343306766206650278396997623168541204188621950040897982589558562825857876037552255113778206772879624180755655797928335554258474667500270363977512621121693675032155295647296646179053955610084765998608031175988675148350048119399541396327432007702996608318113917876658884658685592418265117190506964781481628065740456249540830013090491018605458546061199033963629936151313787647077791004277582991174495359597947518212369662437926811757534923187966853015687813127771443519856299262206124299063382291294763470523315502252655201878938892944515879583290339678187102567685569954800953905541883362449282449476170145499840354662963123334243235227553952044862507976329604971428922980862353613236037065059619261811908820191078655036706489781021583090350075489333176637451275765060117334681450575284670395902984393118010526360721434035067303604173061442248142897623347900464069958677746702952721288317687109944256174447518287510792335046540962487344369825857729082689024382267640624045849469360851995831431693575885774018848773548851105383371529206429914898058287307644848731098321050177418019728697915535249581364547492629346799079220042965244320185784251854714352331713133179326969979337588999987003644614784984976737006767535802463998679334726058669616516214237730951966037239477831935023892536465256193182489741039022122833923855813338132876086557152778480697155493216211542919652737947478069419445541116596821617288950464611055227155049202417932211869252461283747905698066023255386980562757519486585910845212090155640542141650181850998974057225626288707081990188297905226004152184024776628592036577875321835597250383555948865317134734494458505679328193593699842213914131453288356644198224325484058783547918683074805173805277529963424340504537897427413433803097736499793025248486506763004782007920881688379719703297351311299060632275845687869020530129606647533353122390007094817383208841881919432549316900577743377940984177992751904523467359458307754872904159426920531662793372819867225333196809009058447077118017821051921060830937165643930853068191120200503894610479679887327818229505330376249871440585572219367991529790150466694351841751005512953543628524496988165670372328241364346390905101995309044493404764715915929892970680808403815358788472447446348337851287702145803536805815807460168491273041702679542253108883943766923153380109475751575232628781910527592700869304167313964406366755102293964053839940407663836133456577336344899741804189452157048013892786362748101700825545708056017841721906208613228695710074327579448151948573625500438396917488917560564276417220871437771448690187231236953556822556760151236908317235229082190987872265170071669699237401528195577906148053694275458184769038857607555536854300865847727431362259582936847603988200045946190989368068801051233942637050844783478482174238041037830234132779181035944080776014228283878247289673371641)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [315962589128772857163445345097434573428203766727994342968079357593,162846008236308458515116842995943478940,296214572969648813190059710,247857392611126455057880767,10385831759876785952599403114960577,1388479678098059412730778509784441472161476,85080896432375420562882314982115382981,124236203214690940100156617822187967494631274518214,15578683325577255249032180760843978,6302376028717057198961912033585439173069093580875349530316,46773717464514481059191273753346394406285044619021,1017742977582198282897980161944188125007675701120407312,2268149173217337386396398950161,3763492480381300689674701805331,37192960029470453765909,3773396000990839734438347642646,1045472392893256610124430724168982758168347,303466651949645713753872255,76734430544409790058003468433990717315016251138179983305021315,4468072241212069766,30507200387757775583611032619194250,422945295788048051822122164287731481256393398139467287502978455522,2525669720921750189604904671218,422945295787901383556013995138304650781469936059842200853090834419,42077278844858246927825886247133146172122081368898091373489087145814431743]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3322037846834233058785719014778494162604855388644617296839284696261070502815427464731732096186820604106627049574347470296232583818292589530454455654761210520125414473587314536249961440163992803032127355790663396822631819343159791479975524458152245171695770942571478234015866927520370378553227939008156353817198612687883271473346608654838391229192462914017204342239116092450123708429258121702323871260450075708765660917716847413658238512269812279153912647063283425859326579692793489887950836754029756600825358860357636701655991685053413806520519953987030561030553537159118664645408039665522441661457911598029899289525432666300028562626956319577397673770879389897751690761975713057467202056865892304838088344539653916760518774056757206002059508124577872377467250463115699889023141880513745186005778996449745318156658321115268237035411162908325449862696876694893161685727707602816833744400578140996895509408479407199103637032278991580988210469328780961319267619527359126361257912982002955760156042010770411353245373498035661820554989113170599275373785688803131815886947321236690679133837905221860894240763719333644226853481280895011977542571520090051306784172323127338419947062263774090453848295140672562185094117539584273029668313244885739068369006835454731087339980116980351657178231965458119657025323862034534945799441341958763318251749890789371645141303528983143657722540127705155632411398435555744294336196387132780251400223197917727551888780223538404616822601614184314129370800036100539726293361351093870152961943140720117570765703406681679175301097910214859032053612461567881378522840331238837921892150691600174000244183536454723940611530986465376915156702824451225148417481395182998974395253123465775550946623312407733642931074316693947923201100509992651024462053388297676337691682861356971667865222354292473746828017498309126635477730170487376427298678920102112795623438667724209146294584610961355465698531295569093949232995372492027205462765886891521873977318256465604626630835403239294444037314332086684480319124714941440994791229377168796724221635830089563074438918220328561133139144504087485944909556589366606180628798829883840533681176753307891604710584841613056085823723054097733677255389243084796396220711242666016620043055729493610878663018098672760582327299959539620590531135620886518983997961510907296326295222654077860501298596596471663313318682669005070841361686524871773660959989862865545562344703274589938272730292391350507397348158751090680680404756398339171164452566666117430772754122246150417085449409632839682978630893980789072058779692618746387128364903737788581623183624698625591357806870586403617575296090731969681735776814718185809402015108345014921033726649591919677282764313903734791321031584791131403154858891756714745178953343717308239894260919492071708438290806414181466390316754520532721816098340443163258563357209285240324884106033758868)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [290170533230540537913677844,93912721108125070913711151007192986848585329842356,249914985616125770868377612486201546934,8564488064509750691521599591375366813428750519,3525793483662492838916586084538,4044307961255114455027606929605663479953927654720903976010629800663230,16772011690213524925641199232271284586276329666,56650059098886318151846170444944745255230461067795890562472141,696982703574227486887171208517129172654286,10214906555372179884173631266926971568894515408,208704374071082225164718702680987834584,41524208931732596742440694915540717370432368496036039396813973205374998767,273244834823031467629713648,51629113488062816133799269612034925916377921569090303138109902,3464767863094488146063853793398115271604716393076874061563102975924727,249914985735011550138163401096981125629,288967363785965592708913663]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 386507324019299736437600680451225646328436410292635019031772868691669206133648745260578310364032179223781035428227472502578773588258361124762875015471937656861559862784189745582469912106295894212527116060106296547709093770303260749226718800629749028910704997205804351100915435092107724059766304539557613143346014037919867317220632306627942530464620837011008567976741715188744310711928515261509274666911408648414893154453443435155153679430646418366410387740102162900914673739230149707892745207461366871624383532384543936844752334228646728847341987064133676560274608617657793111479822064977406434554640446087742265664490018111652949283593518838025760102808104178359144971206396676528359916754727549303167499727791445438422433215759460797335212764866452853658755624074108677052280089054269223624553430514764228828532485980789908608875246460449892443153191175486620095644355977472049338501257748217353808718210971643138965421715951733786254548602524603736390137003412957027911074751716293543874990976131156292254793371599568234324846943624721961514378730420758075205588621326055249618090504327364842566411064020122186185604110207633306357406016877512733093534625821361243479837929290789815401075210998018748074816531340390927439941834356502491178873953571616670803825851855233087950787949131612005362925621813786225564479008128171854613665915255379763896172930926147316921709239207770789996914689153046053859751122125062109091325980900875534644134002658432999884727041000532253330549964007326687881198613678522465655174547066503570720709454159618344636021565163617455122762040651331048509115519276735858081303894906114342377361640297749624096771346400914674254630425786060680536529311759620095669882530270223453602573999862960357572095371696263774699037395414461426547374940385995229188607692241691507987057738294297949201034052087003215849153905481878990961752410403808671559820945013768801839070617433306590797880667166001817273274618746823827814658770026745798901122055997297970510285366900374872366534840905177889525050492588956792948142256915924334531320919611784576762988473143568198659307169812773487949409903447222153300530460059920283205647989302909757769758803550936069719427056032964938887864161744439081676522102356437110984227016820323915434471756744548735150721965514333970706132770234584650901438644905039547517784805515316276634306525301756463432269300468499459712340880223961917618617202944031020434300236021498499266805458547589472002748183239476945725583726343387886853577353684428111661876788748583693959104064735990208255032047047042245260903705403148292973365525096745810483652091422274812993858543905893201199289433572639906888403663549289158177004570533993091073077080942071760904941089117184060286410509957232737082598497501363297783053532415991498540467724238060527332045047773440246940089599641532679024558001964788315409042158774797556)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [232135009168210984311364284,3783299521305122776650426030784,93912721108125070913711134081787133045951819586241,473909547334149812540021442,299849024472097779043277507,6302376028715094678938597043706623530883288870445931994021,769333011317760580925121610398013328120329574831528871,2971186667128732985183248456617,15254224195458713541794656292772778,1267801728500530170732697525167,769333011317760580925121709436843692734776472100576178,93912721108125070913711134081787133017364517264307,2525629821499131894841713499060,459410260233473144847768501,232141652212138812049333174,232140471296223737095265207,19148496369050663838468216095906744,19148496369051549390322921769409465,232139881000369397924502458,232140471224161745010826171,232138700336730668893871036,291379459914943037265288125,232139881108508565539527614,232141356848038860350167999,232141356775963674126195648,232139585888532598009240513,19148496367843361548555433010404291,475136182460442759760321480,494478995574276826555620297,1372183347169914212205416664885400001485772,19067366730638566166198817048107982,16633477576990554415985973850938321,4050771934844069234673156004819,18580588888059896830336919777188820,86604008479782674370668352692182930051038663056343,162846008226408566749270116942721981400,3119760032732722245079463238617,15577900838654786720336648629001178,127614163531601055678312773031934696411,1236243318414406206763265006525355989836213385880017885,493270070439323704447998942,473927257325489637652700127,479971886423562783526231008,493270070511390095652690914,475136183217170658032098275,18778272889674375294321554681001848232334662628,1045415230003843352996321075293932646800357,15577940457572337426774320805452774,15577940472081513693895267054525415,15577900837447484358381668963326953,60264884791352428306217771393523777694173481585029325556685802,127616029879760787607634872989960805355,127614488228443470303939665923268058092,127616192158830149749253019072460200942,4040868419843187223391062989807,127614975214273275823504801724095732720,60264884848223842010313375735204991476347883262073214295219186,34156746505225290970786595963870195,304677641894839427003227124,1383075042016412920180415109650096919059449,4090275999424091673941211454458,127614163769315770942289491918337088507,127614163670260012813214046738741009405,680645826161727554313344698854611398040574,270827718945568233702202367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 19059947199751318688846883762570226647123201998787984646172482801091745008149646739918322690009415857956105580752266486959241959550572537616588732687041005219464166330582026397273559555272317358538066884939049121367655555478862406559905787540103308387087893322081829309224511470448548130800105950176165602448671246047984412695538620077176989084817666358550959727725366161714484263359239191018778193250559200749038795998172633193620576885589383048631224220788753026682829818923059469145774846083713696712519588529947255569192106673719888630273302052318385450920648125723890510284770935776663376496447319122263128072405508961646097114404217355942066934054501764471401347837349010743160889110653458281428996809179698876440658700915204207479105598723193846521251674516731076351113688643414166974008357047850521976891153769716160696268744355000611008542106730057965918074084533788088843446985939184122271655405748748186880884186751379627280749303643110066781578076948237634458060825402901799965124997543593574491719949213508290394793963062052457130103128420075768277463918456833636765808258847031123536455300060378021421179969253121369640957591605766757572889127894574914526095627260052155461757330678344362585833434621472151909067325435897468909619516625636437383267604845749918562301160248812437241183924210235353223309151090874037411167775716301609195820824071344715970439687987071317471700178803279005239605899658471465861668179512703497243038263972565705861909521139134534273658792531796569146831919052619866245276920792471850937946020634402648191626787468881744704376083608914016778993419690095557174732747732290219692864039192315501231638456656954365734784286848412442371112316275501255877848637312978607461042739777030412398770018445553452936474940069593588795291036717625225206263714248114071420656636536014300257412515898787176044588886754701796263438345323147488266436688552767154401140398525171606799344435679317362855265700880350595980691450216273361501661461027414032989947327426176720815700141363224414946464959714582243046506124582276663358998529380801373613077690446405531361192720175716431897182068488423534255776630006212630529700556441715915095786676849327021013119081257467452124211985434143579282484570742959205169682429225472899144571185515583422132907009715175766308311780196258439974697386767951793928387409515663031122169915414657956251758915344426092386712766702235525323197705531524410437665270138486999104155128531041775596872561426978134563969064563190712901136305165341755965917030982351211249006389838607214328606616113774648793895646748856361060212532120768028498929011641549920382208186961021027343931636999842691982187287221410199449353481880258264405703196925726218417030082028869776684708929348783846573436938815930644838603322344088866709254546357127656496241942224302076057590745833621509452734053503115560221918563514034732791528020937989594453859644453960331584240904478840411620458449213028953355867502854543272386599077666713803805210813422717166992024355707475374065538080264278920076936662422039304307725815861427832451850828719837529929645547628301262311117507676761)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [304677642777650522117643267,3070244840157428127490381028357,499301269460948690666626054,3783299521305122719464814517256,249914985616125778837641376060657114123,232140471296223759107628044,1045427857994480340233488604118344894913554,1938474340558704874062212580968800921459734,1938474340558704874062212580944608443407385,2816385694547809645503260809494965861001834542748819378861636239664526190474861597,6302376028715094717050887726375531992010513677036320365885,1143455502731183456435861761287048111644763196685426007,2693845784153945568554172947801,127614163670260012812997849763612892506,68302468633620555693655387490267070788376840359877465552330079,680643165433878291637018535608583059184995,10304702158946406833266715662982515,153831611800803835656563929246693462784666524196213,236630168525242201011784164345737682296,310728914865500546450595193,19311191453972050033440985976937850,232139881000296830157069691,308311357635548745169902972,310731571052531972550172029,232139881108508578425085310,272039155828466208938663295,299847992139194518105267584,1372183344898086254096457799273800088329601,18256070323517890667673397472796034,37192905966481296629123,304685908342177009932180868,154206026194367353669737671591531519365,232140471170096582067494321,4248712981639218249496684764595,232139437827973541248015796,156864482255283591675075141295144312246,1938474340153106203218856338256224802446776,23041728536384761556603573106810298,430395450176852902573907389,76740512034488952141418406791144581120182030544107210550320585,34156746505225290970793199476383178,7356553326199199464149581998926380889080499465769812368843,1372181349433390786278188662148619383512533,36159077547039965322723,63077026446637201794897521126990898939852001720108248793587187,1901701996184650253465426468340,3070237586602510439711037300214,93912721108125070913711152215675850418264852045304,769333011317902145035982047239255274009808301632429561,510158041834010105955052787638217418586968061829238058342241181178,93912721108146339372950006998502725443462118678011,11463955213394173695521378227713920673690590716,1047161832227584051608103205607144749039734117926851924287248351514842305950333325651502603775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 149177229623694649362274091023020712931555197381181337988961867633836125310580962962079336768709398412787098541607436459014509018592587278041479990871514746241322208856687124500877399121336142409454102145994265438968440630749610987829417583034807346485559530019927303595328858406197438639396027588284845741547012999264410047031523509227554416416600953431666652476730153033941487456076323551876948727236248626537366612464171535731038754060069366035947449303003327671826643268130094971319255040745879639209659082233611139530811190137673030179663422027386866979498348455622903439342543493104127300514011692532009902939612745515083470353654203570671113858529456422859251474013096952049223110811738678088106570713796336745152593937465293404908339503003145919011882527728104570467356429469916362428878018106084466621455174732120553972144728295957784672293987937745699430778333918411928294325743500644467243513305078408599322224241586341442368575309952753433555754775627313689464053140414755491905985036095144640717271764015563821685183737816738842755837861861014739916849412819054752274753706646925464210605135831570348128106346633598653851827926173719852826183733551053308811754784341095797935004502608603513820360557803356766618053457906018700965175193988134964044068747416247212397415882611947857536177894855881780334563130854737216829813402468964420520290375327526811481173461276657692867843283983711275402361165024916284356334904767667661728590437515590128203092965788735469468320586396832381711623887991500576404594081879282202911381681553165924084016321705510255839981945503129867662555988724676522231423538342866168680924293383721274334278970169578305407628319748323777241129925041341278509532032704670711770340508543833912346117208310347229373366981265470815712178557402361394510627630751710703147713500511776667232201354975767075926117443559388760296730838581039271488619696123378272893567353552940374532558230106703298612626047546123312874376325649257963895656731849395310735496510891917989699082494527736889335957071083439101364331579355575763034159826951504125422671105636601259122736945573949827012880185325452141973888747653410636900308230988943844422134918345026112379398951182042144083260736939037249459103255312175132826498102353072792380523509565093690572472910775775850652942765378445820954867205016665245968301164437412771249334121464587406485357519977676833404645113965622533049661719386100383531597822057535310064452968518275863321674752032685365980025893313573261881205583834468560397868985745537913399014136887660819187186652545377355269402735235065024908101833035976501986657173256897657450725915702900412944602037771335978881062836389901189673008170664958557577877875256559124279280585026657215661128630497369499047202038226603832394748072982994965463432581837343392872302019982464150497359703886910309749872711472954947408694921198549131197701164026511979605102644554017653629078567939613053136526188310459174549900046901886868340844768169906220549280651738589418231919191757177462654796039426829708163705537240178419241001283497594967451304716826677228924190170749497780710001365746621)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28885518618802798897955009057824288,769333011317760580925121580576217928048798833763589673,86178354999417068620616655797783132912655236939024288046489142,84571122536404084144043170025617659602288992999746317742415623,422945295787901383556013902555577818738918572362107815271399726858,20643154527465475047815109748660143386921214697372126476498704422481366641046914506554,769333011317760580925121580652389404431737006572085215,11463955213394173695521378228578664581388214246,11463955213394173695521378227713962457816801256,70273841001248040671441768671509266682165122461547464371258327909369827115891753695457034414525947903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 690133957939529238356588186961717015777599171787550780417458638540922950530758627444859086949114369480273631396590980007318361205664811316223395508596572728795728310212238933056737618659361924225323350665835003825915346760463316285552812691174242560568742249206388389792993696480862699892115277543372557231561179835373688932686254660028356667521559335227549490236211137971810304538972056906944180027548194534166335218975899435430055871685674914696967070966576663181499401718751234303925980988117770603671443614350897374523653778691922822961588882425550958126447614944307573635245832049927091148928780556426222440269823808227628924878678953565777495715302067114536831166267614053244492266181980986243606083415259629261577085782130504450946251440065650828561613567261330368961227854666418563466078006449954089290657606240262179190409889215333574129182324204719965040871424605998416364639337608448051329575884643640213127619135072708207064332130037218919998004061905301414369225385633567360577377417833814608585540824919255715689911466139689913952184986441296849165036459405386778889904684491473687308622836804928475883095508693874076751926075417149124761312045342879179303150063831120719710863168305310062759982146967342767304077609288965655291641154673085793491572014603558104536714566923008750453987947850543571020972056181998352319899796714669672651713456693981953126377626611831295875627152398652172728618982739316308213165349262005084042433459441114904981349464735305645987714945290951626755557815958583274732784536700571533786442082408373835335210276653208359738005684202957519355162876870040725799761829848863465767194255811573697194476994725947003120481273983524555012328373203946447164080134500733521656636949085740839323711101427322232392104839318261442789873528411875927940655002511428042188546828928215891282793683286278091589270995029433943811856341902331112793276016068541099743449182728027362255386321731175967573666390629468377571732442099883397293001367038675718221239277829445254149027178547870926750147637364427535404079496979423376523947441825590002929766404308492486983039900173939154855463206826960369796396569123998956029845711350793932609753614242373677316335056931565606735367337580424071836962377661283107032233592260076810691759049957449862423405100394250278611819825137756203004657419127757333108948399608715015917498944591549990747880346165629650069397757477366566963296701677056044693928978765554932882121919964724982464616877045289040379406079110191882817854338326077415209540757805559386244537591554585718497357762847460636023127072418958253376015992757421770545757657584388030508081344823667738431467586936813597838319570767471786157303409479714832408764449000547608857739660856376090563817821882564214973930422249774655704823684403215862494377938030421035378622006181816332331436773911240621826816940050954223466406589574253852385955298897361168921115935231784394760575921953983626645795363440577121)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1399408595385030968691574490687734457213040]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 113 s8 8192 (Replay.Compact.unpack 113 8192 58944400603417144879253781125580152170685636976911052994033620932934539733847642472930670355250825374002674646393614741566685869970920721994719388223284020677123946031049840991379033650801345027219172843500106342080673757951096011021784120798278747260009517945836702481196849073314740544653236403114939339581090371975890172220032381336692057215123554306330573066547801053008131870486796497059269288753781176991737964212065408329077625207760772412716182566118203962985197114599109327364717585758319381085053560996637742717555521881027931490378449616466594520269137077332621234842445690624198032704388235132)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238877723158037561365948118809165803289194943795341981711308440727861583675392 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8304
  rw [show get s9 8304 = 238877723158037561365948118809165803289194943795341981711308440727861583675392 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have bit8 : assign z 122 = true := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (238877723158037561365948118809165803289194943795341981711308440727861583675392 : Nat).testBit i → i=29 ∨ i=40 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=245 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238877723158037561365948118809165803289194943795341981711308440727861583675392 : Nat) < 2^k := lt_of_lt_of_le (show (238877723158037561365948118809165803289194943795341981711308440727861583675392 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238877723158037561365948118809165803289194943795341981711308440727861583675392 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=245 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
