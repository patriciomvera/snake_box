import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 7147429601283) (leaf 20341569134595))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740152582149) (leaf 42334217674757)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 7527046286980775231620) (leaf 1171471)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 98416291111043)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 46730922074131)) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 47830433718291)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435)))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 13745439023113) (leaf 18143619751945)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 120407194820755) (.fork (leaf 6862900449933387776138) (leaf 8043618172539944263818)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (.fork (leaf 52228882915351) (leaf 52228882882575)) (.fork (leaf 122606352326807) (leaf 122606218043535)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104910) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624773776)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23642117529603) (leaf 28040164040707)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417364983939)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 55528357404707)))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125906229436579) (leaf 99517145063557))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 56627600613411)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 22542605918217)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57728185999399) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (.fork (leaf 97318121808009) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 58827831894059) (leaf 129204361715875)) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 1433647)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))) (.fork (.fork (leaf 105015240155303) (leaf 131404458746023)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 35737416622097)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62126769446953) (leaf 62125695639569)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320592) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (.fork (leaf 63225878470707) (leaf 63225878437923)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 99517816152213) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 103915996881045)) (.fork (leaf 9002839869819446395028) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524816023607)) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 1548349)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 68723570860077) (leaf 68723839311917))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (leaf 35738356244527))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216705591) (leaf 34638576082975)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 96114251522628260181950494) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751483038) (leaf 35738356228129)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953509409) (leaf 70922862534689)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 1613893) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (.fork (leaf 121509793849541) (leaf 130305886871749)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 63228026216531) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 53332287332425)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 123709622493337)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 52233044189259)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 138003676356811) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 105181121517887267174711324)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 106390194929471084095537184)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 61029808136231)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)))) (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076801099))) (.fork (.fork (leaf 67627415068747) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104127590605)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 70926084202601))) (.fork (.fork (leaf 62129856913489) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))))) (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))))) (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 139105067180221)) (.fork (leaf 139104127525053) (leaf 9445872513900345131228)))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926889394241)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3547567) (leaf 3178761))) (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3244301)))) (.fork (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3178773) (leaf 3195157))) (.fork (.fork (leaf 3227925) (leaf 3227927)) (.fork (leaf 3424537) (.fork (leaf 3522841) (leaf 3195163)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3178789) (leaf 3309861))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3522857))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3522863))) (.fork (.fork (leaf 3359031) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3473723)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3211583)) (.fork (leaf 3244351) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490135))) (.fork (.fork (leaf 3178841) (leaf 3277145)) (.fork (leaf 3178845) (leaf 3195229)))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3408225)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3457387)) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3359091) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (leaf 11275395112))) (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682))))) (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11275427880)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12483387450) (leaf 15033524320)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 92369446043676)))) (.fork (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 102265050841116) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 131951865233436)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (leaf 92369580261406))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 10603847710) (leaf 123155906297886)))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 102265856147496) (leaf 13892911144))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 102266258800686) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 116560312827956)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 12482895930)) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 15033172047)) (.fork (leaf 16912449615) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 27, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.upC 31 0 [27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩,⟨⟨(m.bitC 9 2 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 1 (by decide))⟩,⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 42 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395867648,36243148801,37316890626,39464374275,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,81366276542476,151735020720141,46182978195470,81367350284303,151736094461968,81369497767953,310099059052562,362875617185811,433244361363476,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,59379802542108,332092513292317,393665164447774,464034445496351,85771840229408,94568470122529,112160656166946,367281180872739,376077273894948,393669459939365,499222576205862,376077810765863,499224186818600,27651706921,57720213547,62015180844,53959954477,62015639598,62013018159,178140481753137,230917039886386,195734815412275,230919187501108,230921334984757,195732665831478,230917037920311,459649822396472,477242008440889,512426380529722,442056560644155,477244156055612,512430675628093,512426378563646,28725579839,398961164933269543421546561,58794086466,63089053763,55033827396,63089512517,63086891078,34536232497912903700552,178141555494985,204530908565578,178141553659979,204529834561612,239718501879885,204529832726606,459650896138319,486039175204944,521223547293777,521227842523218,521223545458771,21745864789,25503961175,29798928473,21206896731,32174977212080062009436,208931102888029,208930563919966,477245766996063,490440443531360,543217001664609,477245765029986,490439906529379,472846644777060,490439904563301,208932176760934,208931637792871,490441517404264,486042931925097,490440980271210,552014705430635,34536448719079703908460,244119770468461,244119231500398,512434434576495,525629111111792,543221297156209,512434432610418,525628574109811,543222907768948,244120844341365,239722258862198,244120307208311,270509660278904,244120305373305,525630184984698,521231601340539,521231599505532,525629647851645,525629646016638,516831405510783,31947657344,33021399169,31410196610,31409672323,31408623748,33021464709,31947067526,31946543239,31945494664,33020809353,33019236490,26576785547,22281818252,3664450022650534889795930886285,66311590030,67385331855,65774129296,65773605009,65772556434,67385397395,66311000212,66310475925,66309427350,67384742039,67384217752,60941766809,60940718234,56645750939,302267762492004626020765852,274910391472285,266113224183966,266113223659679,274909317206176,274909316681889,556419732115618,547622564827299,547622564303012,547622563254437,556418657849510,556418657325223,556418656276648,538822176313513,538822175264938,538817880297643,279308438048940,266113761120429,266113760596142,279307900653743,279307900129456,560817778692274,547623101763763,547623101239476,547623100190901,560817241297078,560817239724215,543220758712504,543216463745209,279309511921850,274910928015547,274910926442684,279308974526653,279308974002366,279308972953791,270508584964288,560818852565185,556420268658882,556420268134595,560818315169988,560818314645701,379611858025047785011482823,3723878398533908715133967536329,35421856273850892062926,2416744297419774144179768430799,295012731564574974149791953,27451673835331179581654,394127675786517427570020569,25962752021863695240977312612389082,311907879299243541086212316,23909610725211147210973,2416152799,4026765537,6174249186,10469216483,36780085477,38390698215,40538181865,44833149163,3490025709,4026896623,7248122097,11543089395,37853958389,38390829303,41612054777,45907022075,129757137703164,129756063437053,129756062912766,402469848453375,398071264547072,398071264022785,402469311058178,402469310533891,391706724319651455163306244,31289353326164871090437,33650536567599693697286,394124871286943072905269511,33945864629959086248200,191337842970889,200133935993098,186939257491723,200134472864012,472847183614221,481643276636430,468448598135055,481643813507344,472846644646161,481642737668370,235322603573523,222127925072148,508035851194645,516831944216854,503637265715479,516832481087768,516831405248793,25962752060549764190503219527389467,25962752060549764262585005237047581,110874169630,86178107679,2476177510334501902959958921505,379619974628471217820340515,305892768649057683332469029,257527913381994995692802343,2079954478262363281442927644968,276870726549865660946780458,3179184782133857213496648732973,111947911471,110876397873,114094936370,29856974723800339790458176694391091,461828554846805744978694453,473913975381508598435877174,2476177510334555939557612818743,494455678061052546466844985,2535607095586705494856107430202,24339961177120203982164849943744828,295012731600610359648588094,2060145022143449308805405741375,102822875456,116243075396,301056917940763964056211782,5709682305685905030576451060872606052309700935,291385511383846930658562377,36750364204313750999371,461828554846805749273661773,295010370147117758516138319,278084965896596592349352273,2228553225847193157073919119699,31288614639056880046421,3268312835528038054057002471767,291386101679666085457367385,113023684954,110874038619,309521760167592166357209436,28042366043830084112734,229723062631056051436032351,102284431714,3773395991840173693419877044579,696981374102783336584288512231770890441060,110337495397,696979375635865440794415236090395668844903,478750269027835068952154472,484784271504135513069195626,102285480300,3819501137640591726,295004909280271238586569073,2525627403204806843238224007539,2198811231504886504404969623924,162185370026511246986551563982979010933,113022505334,37783417958417406103928,309521760131528172886528377,3783299521305122794240196153722,470287788290532664729211265,105505984898,20771653705709708188292620749050245,8600633083084023788327799076557191,470277161668759962972721544,67797605706495997883648211980384342412,309522645683378482124132749,301055294375075096216506768,664302963572076130396118206641637491347860,3070244840157428127491185906069,102283776406,1992894264339822927009259099388007521128858,309522645683402684265075099,24015571433298488652639064568369564,27009186215327559356829,105505788318,3723877189608053071708579172768,309521760077451992008266147,170161387157184808187556202357419348392,461828407236833154376339881,3763492480381354750471275680170,111948763563,301056475002715806500065709,309522645611327497235796400,20771653702081897369456455469699512,37783526058004213338554,111412810171,106577957308,111950074301,3793203041324257920268678074815,3783299521305122734857978089920,309522645737421677652578753,3525797111177821447951515521474,116242289091,203122561411852428332896708,290166991942058345046610373,295012731672674566863458758,3723878399419406515654096589255,308303240906033340366393801,2357267556681259363553881133514,46773449806549502104435078530350984275945695023568,309522645665377284733538769,2218609807291405805607284117971,2218609806404935159401411449300,2377066125382031045289468236248,34536232493505190302172,297430878405763610013012445,2535592586705838537842948084191,2535609513438380695724521132513,3169281252668854067275066937826,2436495720376259463441191571939,2466273982050450724810612576740,37634654943360616010215,114094805480,2535609513438380711117683921385,309522645683349892941976042,309521760131528172617109996,295011697718145550341771757,696981374102783336584288512231770889916911,37192671561568915329521,302266581756288516842918386,37488324078818037895671,309522645611314291016176120,37193104116044647141885,36602664210315653419519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 741570650414530998034871560105850140312889358791873372364130223710286442956356554321019229628884243393249834796144216822675644104869583547192669831499840736129219128989214485844674901563232915163587276632682293426184860270589330822793661284098444776853008218817314831479123432796002671716099730932601450739400122604037414089642711916584862382009602663397352630037883903848234264685454171303003933342911413515393905107808085945481271702248522855781340216356426446681882735737593017211670612741465205222238667543838574975946650894105867159019604091931327446126111549606087933883951030575240446269320089011216440053621472584476331032005433101161951073571029827785020790161008669049041593034724142954861744742275756393689360494269004697967604143406409638993699382858634349660967064409057798207093068322761533132022420506142657614728898424375108946763346539737103295810796549531576204583440453071236265766173881351583186903057679807432018050221893141665669814678747879324709886465977358317243163749789333032469817958244120463918364253635424396868156007067182241706915111960308906379666354460360798042161145781654800736284419278838075848163487371364929797236241687887138789705662034542934438514435395974452151082681527505063566477135834870480653095511389624228458008115838414390196655866273717625328923785565126895628439589111332460353672587550075811207306903486870657878417815914018882993073633540516064973392805929990377888221668086809092080724719744283132058751187386932203926548581458570852750137459448591085973061061718470224984562516669756298082865032100194387163644637584972468675540344716399857969484102148573182612051028942522894589960157544751367717595359032831346744623153755643343505134653827502083209403215806873496939330321668939362292172257304576161250745621945838561051037756334300602906194985153117299320619189374774536984173095298208136969822931181392801331776310014808615422228582781882211251880537765223734285230816543408551110723528724675043004936037692839460613250108017576681970701665601261674706387105255188485992072984528782590244323664755117427023228181871403541705956859098478903828858849913338100987481885771602720778819351111769125497561687615225594002479101081969145838845827624480359987120572286007021760236668924038366912339712216309134896975862719798330480827703661291543447130988610805614040109606878186605252515751913635742709476955908360958718373378677492929446397963049195658275159715288315847262004098214859870465280997318158971553202590114431231425356544570976794700144209539120473232276587168520093458454588807531228627376335479969149798374658957246153877211004619945028603218182284020827345848439198901975813771447435249443219936769756555551464491176606727247160994938043095304216385332380155711223589661906731538580688029977164591919195535575340646942524522365757087290954864362205983804236596070259260776343393695905281195411959135049922734569596699857070174151618167563776964111343256404230235562515265210288484662189211706040175494178221746320955744949344418671095105332097650930707122596301855085610151436296606988927799218970964367073358011601089832603740297573902212185486424830223159755104991968034294979848784527141156722621872610051615115880962735231235178387003627383751595709965775871173549953481137055667414324539455024092382047628649758183077165032077086023911991022497957209078041918361588528373480817192259223158826784885847878884658125962967080813804084382897144945434247007319524564615542182254493065341359282678473089012024301747123500706797659890054185444842767614477188470708955564523609863884070591708463306156409095931348872242534510608874345200525396936314349911422063780645137542578017890924262645392173441347978660941719124128957563834922494135601498255059696896207939468086415491407251527747407211077072242532281590247059053777827293203628604848940961446800879561353468566826992152109947240111431079463445856437485730822002600042445449592306179478294778477428228835007971465233214539492264803627666297197781493486310936707479904806818784038365949531971852103562114743057060687187633683706077059243387338350914345858115211229078128959776818799832032606296188983514346348227780506411733139072560309108022674375237114193851449892203595215624377264171083012546984893931329504987470568606843999402665965242555553328044160522036595409965641440628964161984453776498407505922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974740725743986936139547644416,696982703330798953933988280747377105998341,30830530399284500837764638853992966,99062551047,3773395991840173693417729036808,70456386216624323759461067773664432652,309521760131547963826409997,2535602259293131199580342620686,115170382351,94768239120,2436495720376259463445487063569,461828554846790351815905811,30992789678531565930422283925426708,287752387290192786956325397,30992789678531565930457468298039831,116242420248,479948568225676996370371098,101210690077,479958604479581744309408287,70457359891139638563532955323616924195,110873776676,696982703006230821012279327862065770959398,461828407164757958756635181,114097164846,2436488466673677722497690833463,696978715322273227601225813210044405649976,3723877189608053071699988222523,3723878398533908723922275439166,3723878398533908688737902826048,116242879041,3763492480676610742045980365379,28558900509164714133691705498047045,2436495720376259463445486867014,25962752021863695313052498836361799,102821302856,696982703330828645146361929322973008728652,696979375635865440794415236090395400507982,2080014525801965732134944946546010033033808,3109780340941191465814249509459,30506011840789780536712618435154516,25962752096817538850997489246409302,111947453015,113021063770,36749337333016075899485,67798417171261757632956485501488140898,257527470516024240295744099,2109671086638215580390232003172,114094019173,309522350517430315079471718,113020539495,109799772776,2268127411667032521142139196010,461828554846790343225610859,2416716485041508486718147039852,1822468994867658184605565194861,22068053988433240810497418509587054,29856974723799011120428926998319728,24583548243775866126092999677252215,24015571418791378817272311907095161,24015403004543193405155310282773114,2773151323824055724554484060795,116241764988,67797605706496000835523644320311874177,163514598081719703039442565708676731524,305893801864919384413311622,2505873560773080431897114186377,34831632655246777520779,111949288076,696981374102783355927101626065837685215886,83086648750900355681845256572353122960,489630011036498777707057820,3466348180898822679940456747678,3723878399124258614864468775585,32470161148251430589091,2228553225847625515833628431013,99063206566,3179184780067605682467221541543,696973397761173752458366480077895551161000,25962752021863695096846731642180265,224883225155995071631200938,2047375332365407684828060050179816663683759,84415795448678549124518348053125010096,454574999821002989960434355,379620269776376397172642485,37192743583977506771641,299836625972093283296219834,85080896283817780883480220993607144123,1257893374844260006642536714940,10304662526724178028491843487175358,5709671402691565407028321741493552573827748546,29938104371886057809117016161915594,696978714916565614411619260651752140182221,696978714916565619247766071659951260046047,297423793991242611088888545,188614860271684261275112164,36601258895891119215334,20284846164662158320711406885868265,696981373615926245292694270235690526577387,383168100815253521239532163320635263188547134939370220,168831428945055553578441403888250524401,33059484033738884518643,32321614270791040504565,3783299521305050712447506158326,37191986873674107359993,256314707179050564649095931,83086648750900355681845256565642007293,24339961183164980600127593654915838,696970071039894946381681397786508253991679,270822406301289403860783872,696982703574187872805471228394173193687809,25962752079892577412450068075025154,2436488466673677744489534001923,37191554706249824998149,34240472037204135482119,3773395996563116707419159270152,3763492480676610709047746138889,32026394321216353145611,470287197922664710911759117,3763492480381246595901639004942,212686865117708156677037263273415971601,295012731564574974148907795,276870726549887653323346709,25962752089563983969364899496497942,680637185043761743939122031412482794525463,30506011840789780536690616122512155,1125473186451626877995780006771354576774523099680019238,304684728561435151883965223,33060384698677232177961,85080734133502650030519274997690798892,25962752094399687247816819125556014,2466254643221347166923028042543,2515763782460643874219018294065,2515784337298990773598057009970,2515784337298990650452754699059,2515783127635229215281160000308,2377133843235266624492458087221,301058983453555100071367478,278084522940441686430323511,2218658173032152608243228480312,2387030109256473946003744887609,2466258271770738283597288837946,2515764992124405432535915303739,2278072040624018564600384328508,170161387157173929478096770836324029245,170161387127454899856350289872584315710,2387030107042054009225672004417,391706724409732243803738946,2466254643222373994235138282308,3763492480381408751883483222854,3644650234838908650420291539784,85080409446555291025279223808734008137,32174472690159777059658,30108185147923100734283,27451601799733551108940,33945143970446965805901,34535655966783267246926,27451890065298370401103,34535655962384952005456,29517817271173190390609,31583672463447323906898,29517817253581004346195,285340291935891636538872661,340930363327552033328272214,442485446296811935570006871,442483380261475680100225880,336094070185633119124132697,319167042423459685991584602,324003335781555780356019035,442485446314837330271343452,355439244482743809409618781,355439244482730615270085470,423142632894712303955415903,423138205676134613663028064,308303240906033340366492513,279289906697023172663087970,19554540751508868847430991642235758,297423793973223807016080240,3783298311641415378067088446321,35049271596843900279592537636475762,493256788495342665231176563,493257378863210619048629108,4090301396164705704361229620086,4209143638755366494641562391416,4248752881947676631531862561658,113023030139,105503953788,105504215933,105504412542,105506575231,475112864947218479671546753,475123491568991181428036483,106578023300,106578547589,106579530630,484794307758040261008233352,484794898125908214825685898,489619974782594029768020876,109799379853,109798790030,109798986639,282920816586768161509872528,282920816586768159362388881,282920816586768155604292498,282920816586783554941096851,282920816586768158288647060,282920816586801147127141269,2317687329478840810085414736790,2317687329479345213251196425112,2317687329479237126858528920473,2377127796244516895956285658010,2456355958758781233551977091995,2495970040015913402349822808988,2317687329478804772491765748637,34536232493501968683934,30255578934535570723743,34682797512225863111584,4863988760683451299,25680714368654209061798,23319495072034088424361,309522645737428285192541099,37783417951811477476269,36602663928806581244847,32470161148247404024753,20284796639806441709928708836299701,423138205676125801732084662,1198451700629332496592531133370,4169536812676645655879899419579,2416677798529620899475105158077,295012731564541987458782142,35420883269812655395776,897986070980790432665326748704344868022670013302510533,1723408403692193909041206793161,24795342688717003559887,166173459780896683451945461498086233040,305893801810869576514278353,291385954105665107338073042,98525483987,91547014100,46773449654087715358494396872403505630367335224279,285340734711818994744169432,388084079742198385351594969,2060145022143449308805405610970,30506962616218127946426125511300060,2436534410725430145565474788317,3819512132756706271,25962752096817538851023880478266336,91354736381896747768182624607240354552355786462180,2416739461273719756116578145253,4576066273292424167,34240472021809630516201,308312981777792936201655274,30831778316589461103425851427263469,167502525477800362327216208234809529328,27451007124446385705969,295011698492852656843920371,3644748160043960782833118090228,302267467019820483630142454,85080896313483610685307660605618066424,2416739461273719753907621893115,27156778182317086839805,478748793378407555699512318,229723062631075843718976511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 419741773219335946706582644151445021438330310859851114449485988246527976469774232055611773941537137869943910078667733408079974854613332352143251044317873607463442368362978303860497720642093757974022074353662260672997476892123095623102884165017002080656463209117776042173676900845254329220707611583388249647899574071613942029158760327535276823610027054476786098260371527437013649671489523968764564604107205061212057535572058034874118021608667745909648271271793312872800785925232278662083064762367033052520568479633394422757909050980102514528881218388914101714213200797085163720865407664735874662304699926648378127233008291635547492917224822873713130401972760037450308981229044402223555011395425286388592236477650521543400897927475372354332175003177937902163056939171207708923688782482504050485138010327102273292536204478669488738696462498366101528328059587153463635432478697262350177360846813002340976703961773903140268332304052694312307562379891098537840649218252054915024537098941035144187384668141174639273538477015720467242491793861644504857184736335910557735915060438778572100557506039541366382071323613353717322551816136034343540835648249870990833018310708844439433436432216508967221113086564896762870942753750022771828494295206273036831112183468832132767258110551176900762354405268979232017045785714331939484222907383417003798604972037350332650713744920354443776060107273994740856383297650344321147296727726465629484507889331313528515072444634208065914591406242323907225801205461144557936153308078344407337779341197600852579932372776395072994885480217382297944134584242230488956603738217926179939642328059318825335392601936761052170947988276055749545146188962244739489607115902977656540830053779633990547429376091210571313773368773698935125869967049988921394444397388974421388325718212416158033317630183003546521587803329720805419186127711114079609857784335542686329619378679167049647827895260710943125975423940953531677761944730207598755935990623163226097626423542251341531329348029651411696923777235111216804066056940639152838852886664821438345541669840379953413183846483291460317447893919390303990466155747628687717012562290592583663815446956733656446780771411181225529963477891162108966373059051061401498982718275173718826243518973768815025588709428097112836624877613943361169009375749730000291992781887185845936298429562653103828715074410127608399521964310364811056331086220101862174618644886194286545000362612289749246669309735523147259898456097443034396190574052562919928307790984276948984842579473540139689691023447684082286991335804465643772843745539123206083109823937329290151556471018050760971778348937068694497033059454957152009985761163887965810130715908710256779021793170576659818508873706786021730063145545676698704584649314369669451805086364528556518101878763463623391739456187174111934299560249453482188190384783351104855402186515738469159219667571004393564039798134728497766524751272636319540997889387147153779125131597736974613853069710514252388166169611712227497747726288898387117278587229306992731714262916464236784510027101508188654932531974655892839878264911965258786447930885814962432479658244628427366298072525535673053990119457675628279580615879453974315026604741609808398889948410121529795614181306417639508876792510583898850090912930412305855919779836367868828927988242223325455511419631914213053470346297074218907227222155736796562763745863425525530817352615316097192865954707910866356395038709521479019786200332635370473102766942830774980631396445950423879457518937826984036264370817577690746631980352462836867140522938423119866315573207869970341902567467667256866971806999052196120520534619070852929611125927966361717214159560686687698268497324486894798343158681241267811428500601245089610055798702626487883775337505078649183506495253674049468750169025034640330350264285133371864092532045764851712379688782830175529148927912385560692271029608444956873818819181306435485185029000016229864063455374125173270)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1881891329073773311748234580992,162184639830051325739460439622682809349,2436525944407211570107343934470,2416739461273719729718365950983,295012731564508993519981576,2436488466673677744489534297099,34978377824552296485900,85080896313483610685307660605617280015,85080896313483610685307660606423372818,411048357058066173695497236,270826835087190140470203414,1388519560130853821529954436256943968490519,696981374102783355927101626065837685740568,218840368692951995351569434,2535592586705496226894852920347,2218658173032206651438756926495,3723878398533656513547049145376,3842681951956134581177951196194,279289906678997778231399463,2218658173474874466012257719336,3921925832277013384419533460528,36306615475246240863282,305890702469599640033039411,3723985993964926174641591161908,3109858921414632362678089487416,357857391305911442713318459,10223433859156517706547049635320893,309522645611320897482626112,2307797108824511213115429229634,4107742508908418115,295011108088942715088802885,2218658173031143797527308801094,37045314008291889779785,295012731672674566862410826,32911838036754411623501,2416724951802412882353000191054,36455018197933184128091,298634195532309352269354077,27451889966313866499167,25962752096817538851017280992875617,3179184781248089192591434486882,297428959638095568348845157,2535592586705766480249178592383,295010370201167567220511872,309522645467170511610942595,3109856503562993133419739550854,193451598171349688572155015,27156489905753658496138,19554590269110882534122175406675084,290166990302589734903616653,1285060426603059688532028570113119282402446,295009779833293012843762831,259947093583189105867265169,309518217906306064357266579,2218654543006877775699351737493,461828554846816746537981079,29856974740725743986936139279144088,19311171596153290128352630305920156,2991065034675804242282220557469,29856964820279730287453196325000356,229723062631075845329589414,34093618750726335108267,2436487257009826217531498337455,170161387157184803759436836566828192946,25962752060549764298589608973472947,388084079850297963568534708,3423140386208715962,32617194547928806298813,1344948793871870880749050936797056786633924,10304672454430092956116870290117829,2278081712620871291992487630022,222466703393909317098968267,32617663014660034663636,2535592586410672580881959851221,2525701150630831979031232910550,67798741600669224645452894423341995224,3723877189608053051911195858139,309521760167585557207356636,36602664199304428950751,2357317124706043034587751716064,85080895838114635599865756829499790562,270822407868612443466765539,2297859734160186512994514539748,270830820106540948193809638,3763491271455481086042254513385,3109856504005751019983640270058,631635859755516942799583184777927449515245,28558900518836120726619945607927024,25962752060549764298615998326019314,1604558906218305766707298178292,217632328424945755207800054,290163448527727582668920055,23909790886787887797497,305892768721132856131065083,276876482852898334854223100,20528215254729396253992505972135166,305895130138592277502956799,2535609513438380717724418381056,2505873560773170629250093290753,309521760131583148199023876,1355848464654430051045276923774328571303174,305891440483358999166457095,309521760131563356989199625,36306507388855183971595,19554233678300153756698561294374156,3819512132757787917,25962128096456822802563099775243534,2535592584787088910602568504593,20771653705700409786169412322989338,302264220284781517201020187,18662085000253069805306920808879388,25962742176372263129407868882031902,2357267556533595338971657311519,2505877189469289026185352975648,2535573241236087292592080786721,3377179016499458388449861571874,170161387157165460798983243688049513767,34979170576848733148456,2228560480287842803958927627561,1742394604828461926028754881976698865063212,37488107906035924112687,5040545601560716992998840440027482803316921649,2515783127635283258476688446770,2228552016921805903403476587828,85080490189924980418096507144166085941,170161387176995477069626962895728022841,74445774203715786664649797383481398588,960849642111876933478133627627552865785847847724455257,257528356446190115056555358,291385954159734693022897503,3723878398533872664338930373986,37783490022612004640101,67797524626382444011397843746247808359,203122561970193216125670761,2505882025615091047742397355371,3723878398533818623342425707888,93547390327539895908279510296628480561075934336369,89162127075863597882697831419695154380703912826229,383169562539881979214369774700025911154196340841583994,2971226561680780267947893593467,34978125583382422361469,3179184781248305345582339822977,1328614575402279006251232184760380370589058,162184964348604985494857252019271505283,281709381649664939238495621,116933333724597178116238984825139495062121455850887,217629079942488143663764872,470294576908542163070752139,2060175245436675758910058468748,34481304688683962324103680413308301,475123491568997776618755471,196735561181581219042491285537764316564,3723878398533818590357076350358,37634654943364911502745,3882326258719940343936451810728,35422018535405181605290,2297888753102746234897924625836,299846662153929443692811693,304682366351142062699189679,2307798318193863333446559864241,3549205980934084018,221259843537527143557633459,216422074223769754784372151,3927605124642084280,281713661888771788001646010,51652612997558112589243,37783417916627104863676,37783417958408547636669,2525689065948707416133776315839,27451944108493899011521,47815762257045511869890,19960278086147424687326398017050051,459410703171512495842432452,295004614078322860752016837,20041358196073042856597324762584518,276871021877967608932832711,2535609513881102575493447620040,459410555597559907776632265,259946208121428378947196364,513811036672437910421018061,279289021235282238562309582,291384329711228145885451729,20771653702080126085649225896302038,454574999820965605759784407,305891440501511969968035288,1267801733813949090692437677529,4209143639198070324804252407258,3525793483957514632296224036315,2971128636475674098945734383068,132938216022349793812399602693749741023,3783298311641415384663353431520,165508034338067274143234313648702625249,2990941722028486155076035450338,1267792054142494204109090362853,159522208010768541617732994885961520614,10304553583165017636569135665092071,7789386226204146541703005213365736,1263270388335738587675477683756637178697193,9087618921352024811390322480584170,85080896363065285472934564519535351275,84415876746671973370733302711711667692,85080409535713575534448336886492698093,85080896432395979681468193672747455982,249923746626636680276808676727407646191,85080409535713576568276696927619388912,84416120135610186781315010644698666481,80427868191265308566993721445680715250,696981374102783355927101626057038639699443,109617440305272269612466644128948348147298585482740,305890702577699229794440693,3179183572322485750752964515318,2773168248785530329362929554935,3723878398533908723924691359224,5709671416650406791040807536877792238129649146,2505877188731220968510434711036,2228535088418015971499210839550,3179184782133857220089423533567]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1556762790027591321179164453613086926276852270832676783957180671454842252798830274924186977832779742945234237289591977074497125360765139112709408382311226079160037750275887525856763228560351628950606936282490491434433838616648489277752732445946375544855320425667115185949098376022524073119572849905520983354581172432843604068458408925845636408731071716189515815576555854879245851826995210347346951642355705321890126754530300572268155321028761788362477551175211126206116929083231985817285271090271827954817290854919872530422324485137779702098747763558139891384501928539628857460198032822169169039717699818379774886742552533850574255705980383606777004467319871800643883454632379733885006766736624456896752601425899974881416101617411047751723752423104412667692182870892837166887862768820120803177636836820717608494609240185539279393647322978057999157232575156338199681118584737484050201632274356065180308518835943585165669280374290550900234173164096911435154898460740426012579275639753153439745361036251436618859788888011726578292945704276864809539366199887448488443135564267317855326327854487683997184442794471850528095313100057055903823688947796209170404218407691464374409974825674099105795083847444680926296146386035346839559980049599211353266717820282234236864771398627250604835668557184840336478395766867308890134587144250876228237443262245370341421665342394897906434754530942610399525307645571798793486891762784443476379835448008913883459798044999118460056276785394210111267370816194372271257336981491882126165966251735187638023297705128291902925708165927470364418995658260505978123453992875949665148692674501778696762945433802880321892767641076172669298432992572556269940384285485115596494775879472299777154923356358047983294710538739396013488328994848739108817579806389766307913233744270475348790882063686301681422905735276572175961248822964342263514546280975869443896152907266995159399244636581155512487284276760814338442879481831895145434704239471863132156982299200956337909803578012219203098734679720193839060184549755780778494326457678944819833347477697972212828674005502994770642959576935703008932110552657194250250678201399309393627772672964474535222262887159778382645390520429820881728463088457916177685202503678606277952010485142193182675027734797716491398641985468556026589407891121507983334384267808985386012065358619311746423707311236310058375264669920080462345138727728683702552186998048563872666259822961372182240392596254863415394532590545842041037591581401818289467806551202064412019599968554575247279179425458999746531854787855571922990913056979589152076968050848899297149040710536804428408996845538172609198407024613315194441958758256460406850852210236426370327635594303727976918040416049983521562133087875047715135096331674869801590976477357949671585809234309086908037590828749227415856153055483572140720436706954480815326127375222974147452857256229887517082273588513965228660168041290912848860957826191484932763598720035746340532123229737571668136776639289610028882590863447865466970571599755480024298752117137492370530542242905800101670641797940745963377503502628908706360375304530610385975449932721747240521259433176292411214188116623060204945298092601729664199768864729656093468660831464760869468849693132215384425500343007541503864821807186012184427400276705405079462395876041429725332695282309589989018238039471281837433013288949425930087924644194260834789177324172479459787336652903743502023989605439279344397539633792596142280685608591127033771929290521185634099593787221193424623161471808543007565973854799469888670796665167895745121690686193811993092534986083888209533342146527675716358030910276194782194467853642177113352108214454755855023995609459818830047441584912237701347285412389966932675734498090313873713557538431276103661356850181853189985970446086104671802553433539831788905291989982882806068495663616757632487364044636698969380150718301858023332858561120)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3179184782133857213492353766919,691534862065506381993547226121776928298507,37488252056408372057617,193451598099274489729488402,2139382856949714265776266057237,35420775183421598504470,2228535090779487476296339363351,37340497948865331533337,280504588657422124186736154,309521759915322405422929436,430393531643407235837728286,34536502762275232355871,2436487257009934310518014187041,1822466577016127052733388953126,475121129304775871720658472,309522645611314299606603305,3783299521305050719057461843499,37340209683300512241197,10304583255039596334192866829473327,285340734711847580704871985,299849025319003227543574066,309522645611292308568741427,276871169560024181851690550,2535592586705766480247299544632,309522645737445878182712890,160191284663678515975019082395018630717,25962752096817538851017276697384510,163513705120849009428325977458597369407,33650104048291151484480,299840169602456078488573506,37488252021223999968839,270825949751560991858005585,23319422911065019684435,163512407106055497606972960848680130132,291385954105731089848112730,309522645665377289028507227,2971186667866800910915966473822,170161387176995471165695958634994734689,275658405358227417025255011,25962128096456822802563097896195684,297422760703314519340652137,461842574390338157274928746,279289021235262444668556908,2436547711122496689609221281389,483584496656866072398337646,74445774203719413442108641271005517423,3842681952546502449131768649335,1393966071762472687780312526587237726492281,309522350535468914121021053,84415795191143498737903122121601783422,276871169560024183193867903,162184639830051325739460424228714714752,11107110618461406980922775989652666615847589511,305892768649057669907093128,36601366995458328401549,19797969280835569518415182232163982,36602664190497865635472,301049538324314381729175186,284129004662733820374685334,3723878398533872686337485444761,3644650234838854613822638233244,309522645737417289002292893,29856974723799454220597860818654881,3783299521305122741461758973603,295010370147117773816501928,28883300214535330769677722660804267,19797969284462789789188843414656685,191033303629931729860302511,2218579583702166693220635776688,305892768649057673128711857,20528254874854692134255525893117618,3723878398533530359980925163187,305892768721132859352684213,20528175646692176843000450621773494,1361292982525105630838041568294988472850106,20528254874855282574181072674625212,1393965406418209002295562605060027151423165,849412585440368900802466848523251121002176,3892272080959114297225393608385,3852657999701982128428621633218,3971500243473378634818937558723,4011114324730510803615709533892,4040824896299801541337764730565,3921982652528405034947448805062,3971500254099820245943413774023,3852658010328423739553097848520,3892272091585555908349869823689,3931886162216246466022165583563,32128881893141095034789059252590284,849415244220879029128342661379044401092301,103688871290144790111308341024348051150,3892272091585555914945060542159,849415245194553544443146553105021904557776,849412585359288787248594418033022122202833,6958513139126598181903083223097701277492254418,295009779797226828402890452,6958524029490594052434101684971610074817697494,24015492194255641885658020816918232,212686864880023668691468349528762783450,1198462580961709028253224441564,28558900526089675608296524681811680,3179183572322215534766731335396,3218832699587867427680270030566,270822407724497255390910184,191033302783254999914649321,6958524037466935622428325161483905483703260906,2386991416988733892787251746540,2535592586410618531096072558319,309522645683327902709421808,309522645737393088470423289,2535607091896906265157354624762,1393966072005891241042884281031051231237886,513810151120622790387406591,309522350427382523064325889,170161873984536519601169422356629559046,2921727090159376161704480216839,2218658173474928509207786166024,31436566948994058131215,28558900509164714169720502517012241,290176585582277488735950610,4960886911180758387780826252750279321341454078734091549087745460868886,37635645818847963879192,156867484309427891331859207531239708441,12332715314162286802272137536870170,37193103907133142898460,3931886165906009633920026547999,18662045389798737994164977389147936,696967412583883564673603673563082477541153,24096770406034376672897843399366437,1034566075889628501795970673167860230919978,217631442692999842339886891,304674101705382887438456621,3525793483219698919139366246193,156867727846897155285223456461086922549,299836627539363550102165303,299838398498852220257048377,307091953344616543834380091,10304672454430092307594128318240572,297422908529473087269967677,31436548934595548845887,162180501713343728914594683305178568514,30992789678531565876379096182626115,2436487253762586531287033321292,4107749086650341198,2456276161389500435099696273231,304685907909820437703202641,37487135018548069373779,309521760167611957566510932,2436488466673281339729984231257,10304702164983951516895837552580446,272039745962226158515558241,3783299521305122723869572929379,6958491358395361057160304187082307336793102192,696981373615767788967370575634326090684276,3825483055347323281070230066113280890452743019013804857212,257528356446190115055900541,257528208872217734170646398,17039081617351970857725680492471241819757156226,297423793973223808626890627,297422760919513692418054021,31338430794094410944875973737767286659651998662396132132263817,466979008825040026677786605558324281185314102087391125,37783526016212301485977,2535602251027890870688748017562,2535592584787088897419703752603,132937647976213471802631396047627098012,256315297474860923352913821,2248670961509706490331322045985120718821283,309522645521220304209156004,31436512846421143689125,31731696813386354169767,37340155633507915405224,309522645737428272843036585,33208012896797813872554,34831578539479455078315,151133585719689195734472620,272037974534283957713115053,259946208121448173377918894,461828407164722774384023471,221258367852090647583954864,259946060457416992473520049,295004613916182279050860466,425564321925098646422984627,1257880076069948437562737530804,154207811066227980487726107126255196085,2931588309728621241824291493815,1257893373811242338514801825720,2535607094258377719380438390713,10385802025136883935279261779662778,10304672454427731124352693495109563,10385792179652536075982462998845372,9817805478960702433045069677336509,9817855003816565987181850761926590,10304702158946406058651975116920767,8276074915343750101992632363325376,849412585440368863325766440485143089289153,9817716331555491848114816317953986,84416120105873029470470410794578515907,57004139701048007343242416717052911707313118844870,680645826567266807663659079811692598663111,628658270810269925958467859510202349334260182915650054135846148040,20771653702081896955120884990744521,2466261898843615266239899637707,14168810935221840746445,18256159472128042125131809941231567,81853548186593037870064481060550849173017295067088,297428516934256595875502033,10749993766391024086415186473684822071884781523,30994037578915696630050186018559956,30994037658707457686283865742514133,76734430544409790058003468433990717315016251138179983305021400,270822407310218864888682457,301058835699517911549024220,2476177510334555939558418126813,169496691425450936770802743695002703838,270824178756111697895528416,20771713132868991068205171606427617,6958447802918307437370203529830940570388994018,3109852884902137712962876282851,696978714916565619242009948898823781750758,170161711725236720797125237840035059687,696982702600533162113296851814684260571113,9991583289444355377927523344218536121318905838,3723878398533872721526152501232,2515784337299044693648283146225,20771653687568736551633972863309819,2535573241235889101223127455740,295005056854223827994548222,36601150763316544411647]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2881761588317745628141251412072741976767974579257694038049056044216606408159430927373066356465600392659026723466437812603853894500448465581879975889300953552851712342249434331168009937168761762034317292776690998757788148733720090465811993975664529927055819258365712943134699406671551990056524320760048752472142296509932880427184926266438818319313228507054238140517833092636303387038458837786336388680868757100601880361515616986205059209320476655948144400912307364635699190117389624520558631772913549150876980493041015240016280142187131293517925005740073913504058922508945907096818559863768034137790091682201097105271964074832422216150909825138839571294345412697247585335421330090159734172511751032169099069522059869969479485744207467813773293629045059878531976106813440899934344869420963604480053615933593115930584383195412374029209546439726337534655126897505149305984185893603639600479766385461319500694382548870835146304416346443013444896794028692094760917412584250178564306955687371976771182401744570406493571274536664926674769205241015497801251273960375263369687765217666030542058261411196875079180823701803399447670406051673980329638263853962996323848449130871015170890040853964791287363814791575347606608572416846516287952793319574589348041558929680440916160424429533945870409459374222171553958084683809436909741349906098300804626441652277072332784561298642481355409401816925439104698319908722399073332437998364913207909695114139562476784743121794050431859035539557064192059245413303419799099043463021134917824546238937693801168101122937731096265096082538229116136716776506979303489144995723354114489456794352133855810621130759216781764319820570280400832620393756767097323738131581672658856929266102212205532316386528884320941931422043134404557548541282741114226375461797520944248352919742695352948350195956948100286348769657172705453946368053979687822105075335180307560865107031739494169328934646779464035840377702885418377522914991870634844460282524200497782302614989407300064844493179209245019708887857433906233670272811741320426897739987038289921599692340046842390797780670831088418856215807739205944400341535108558335151269071570295805030886045687733940561986587371216648844947493871074549648696708173633180640826786051332682039298323804807059415177070891987863881838993394375549281120138083880166691905410286914733067892878521002197612744984380174199508081347623053676773707276072198308020950096004607639413252459398873541633110644705696664905082415154993618363428850581492152366010281546821278099974157627352541067395106642280687759208383924968704895745369416721516269564143431638684722623296084166255841313183057856952242562793649588192170047001674420142466409028234738429836499691331883852019371379282353830018337889502729605171443959332868780689862805075781343993460667332838392642404209312763641792277053921791657189532172258784995780865130135112487394439665015278665324768998289731053617907315793271133058582844429914513377486153480323400491292369924951269941064952323256619085238987793144449058802235666514539670164826967752648340533641765173919735579675291478365370237648283357608947972498701978609728736625533264763860841237037180293049688570879411813833960727434959496975894117707424947973905107295822795206367632229978158365376386633454158378576204059921449825520715469645913661427970942324317727753005924758842322243773514091523691296357889786182526457307034306761335797725574164965845464922824838437217818080396254530236224859314267760850977523405796615685546783391978684121888769740502560477705192512513532999249832948142743878554453170330148209395659812354727791858729430250997504812305045914454882866813163704493027421316057135691694329569860974731471650366892909647365967579811632213455836440258790257500509934370882586998582719494198851786969803928596701208046906170248150414623332688656666998943125988440683519693424050806448524643144055880093126634951872373801788017985851718789242747580983281624181159359211980941631000495048133717099265934440506985040985)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [252573440894564768290791220573337688064,24339961226686310358480019850041348,299839283870510164278188038,103688059429180187728095487227987105800,222469359995307095705196556,309521760131525973862291470,298640689669089370341251092,229721881895267356502235161,2525699947904505627032187017246,24339485793635942417332289520441375,1881880446822773258033431025699,16227740231471371069657152834377767,149553079191819872775490958657376360494,6958322560395978844039867062324898015043786800,2525695110135119783458046679090,24339961226687048228242968230926387,24340010752750362510993420037789748,257528356446190116398078014,301049538378357579942172737,156867484309427893102836710599904073794,2416739461273719729719708129347,3783299521305122776650426030283,33507798548936882687172607150037202,1306838495002627783661404677102453683689715,766335469095699577100645845603727825302224624663009711,309522350517465499452086704,232141652194122239212689841,11107083390551246644496573515590518657638078901,760343312114854235745658556886473612167000804163459517,51426725811357810195354165447690693185194418475380418880084449,304677644146914148392278498,152879475506377606607457650665195444711,3451274715078416153516776283417889285871048556931936986057245908146674,112927532612518921111853929023361497222856640130476563531306257874558360489722404266636654841692363263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6232166683726395949778755925576192212219680308666639420606125214499306077684491323750752165320441496654750239633791216960616477174559376831580406001351214477293234481047802646176337309581750658670012126551676634937489734141526106393971474416430444246922195845332605237115319190035988483608114492672317798846521920110529347547841623362406147094714452323515265098394371373073038679783400487315855164456056600475666954074162844464042799488584803719826343381716934234703969984899435647474037981174573701123568080998734092053768277411702193245975109723766287377192838790575187462815154953043538198928076539272031748297150282214442518597031646348979380984105527073811468344618225289888797326527113665521257180955393843656272640263906131569766472129750956210188763446687414463930309167897811988023244336088829136342208736170307622081249407685474677511614585165194234957735040543709333717911817253461777083122794325554070665637452544752859947494447082302548901352092713841830610439666442271028725447084394103374912882946183582581553384617506507533660169588438486041577420151329546207886773349415191996613578656116571816013240809323841927447603797370016705927295092529090001269315277115927209610929292897768081589739112337658363538514032558355329165528599032905641945300404683520365725274117840382423617285737513885091305880123887052572163066198384227353690809697489696126731072910231444765768660172763302017912802959690278705896699054487006161140600773670400005849778508709346398247407613321247534438515905400709300766057830681330062701883741001033630228601043790964314112903107768931563757140590442628989797989592164093345804332085635502098741689498744115350371896622153475798068607820645321149335603549433730716018227117307282826937033795065046468766852946961172078665432094705672078058502310176047320926929062672306410636485724232101039478631050619447887024362076002400485780362410210527286527309665164221540555623203644208939830570817302834458543222251268929367687078966029381938628589467352585727934145368322510836897952016725533264994638378950071015269053281690206522962726702542082547964530311815305637472344093500304937136854459397175410801253253861284037041583808920288398241184624236680166325244179824641788714005707042973995215543212767196394965031271104605127470548341715278845101323739558222016061310190427063441510367653944078717432295298961456482794929414678255029637814759463584295225881795048996205371558979335277199921397359868660849108669555644445931536124279701232325408174826625294802015797181587235353413248748043702171636112318568825113863644620847880956177951221630853885087765916417938720885456330819775177671067493194305893155452026726048345825011807140491135236263247603581719868326559956094595137750677424316012748579897407735910366010358435451943038416506642311409456294415193253316334833442012990642755313881057308822472110829584770632728763347060096304244786765769272803231792780398385192274680903164921552318130513753225266855258818857644756668694530767044495019125)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [222469359995293901565762108,162183016791570212783386305151581821504,93544669304471533145146767904098624933687301380692,2228553225847589487036609436248,27451890065298370501209,290175256083420963406748251,25475964284228668315058909844970076,19797929608717460338546900405557856,2535607095586705468465411955297,2386991415808124235677608483426,3723878398533872699523302988389,20771693327044077426245814973635176,270830672082138219718515305,170160981320802880477821166983538055792,297423793991242609478179441,3723878398533656513543022615154,3723878398533818643129607953019,425574947808184233476790908,37783526051396674099841,191033303774046917936159364,379619974628471217819818632,304674101200849982505523884,93547479214702095701487954995395562392847557466809,6277865078067270484575090036410348897359682532608683416295,1372183346196477364455260487312576555260653,275659881097753318085008110,152214456206952561939174475619861994232,85080734143383199721626390246577937149,51428270719523060680136477595248518033880846316085709420501760,2047347418577496177410013833326671870892802,50624630006999115975434758569205762523862806050642596945861414,5068998211725651176643934648902953112592434889365106925798027409169201,6081612840922295852060964314577499932411864185371779537743,421300393734267062577646394494141574971092262948028503953213627391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 147151848821224751755832838127115711153754229331851286073776209093778531043796191891833940394350929450953081536771491409898511114429707468478087853330505919608270913241751811693192434500231692205302209358960700044076581746018116982155508192297690154907050813895204670000837470080761026690413363085704656641717915416956472585506017671372113969114454260408678380348858210074345945796648719267392680634411366328255504683945439270574782085848259253846622808663505975958197592718165439506992564508770079818505436577426511916142413721043526274823818422251954133691465287302268546048152132154200698112672478914042391941395026187979417685666844222553169219168885468969541104422998568394849732574330409569085031323815428966380756719554148728950205916894373880790279876858371250623233421569015496288642838146738986884845444017980902355494836171370460939838324082632211076525375565901675557809238702955553231306161153363535282998191286808180142511235155188621436748121237497594790484302245811124793656598332475431813017400254962183500693074090027341212513050659694914288435393300053379517998599361991791662950341316634900048027337616684695429247262819294256862995568160024612242572768816113346164484390475336671828038270974621079522738757348195111431291357425659982569000283401759124028584459734905902730529892804724789226146422478726705275011478750165090305982074301664189894705301189439923430970761082930058841659462502553173615599395060883907519251048899433668280343308511142401313558997060082111193275605882546871079370265695614401110247281620952108334069699721619797418614214389311201069261840193154700225804367514173196267031404202312788377924356488480605866760106725397039052180741991077360671618282506923090919890735705615375186184328528772876861060546298071065391795966388555056604310539332232428022895846919121255215599123658011497838143059533780211683227622770098513138869857613714522765023671531002125254106297032752065674292622533377596985046515144323413672514214171719227513046418882780958116682925964023536533253318259741997616756509919083487077003848017019593000939715667012291829794249533430238596192611468527333256811534512001581745837668420981402282552629989556109661071477932893478433460598654673126843933190774798075771708318165554854133701788316559393332028019387315315073173105971458035461049688007935656366051927347752110193832621292247294187913946597244364710224601570127603127906054441292585821384185373159173720605980179492335839369643985811863609235171589450526451196577988716637725949819126078087839303704136353800699924917533944054678772573219464241262661428566078374687757426767497681018888675338862037398803641842607103012725470554446878354998304634919363967737327488259712110169255033216772088087959270507008770798111745801086135860733294949235860518262012763513529917068267886569370943331635645457439799561593812977055737722083645994439225637658181884971155670995343268501241004487625302971610055617488919631235777485)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [308310325320554328553397294,766340951912328932990288002645941696666659858452192379,20446986576275353113437286687448189,355440572648317116497337488,19797969280834093634738913020615888,2159214075209427107596873899217,1742394607505779636815549429942775161167065,1017791214227927064858658581561290757905919002899258619,11374757677786755202008910901901701267931208964,102316087614380915584058037888102841990663971314952,6277865060162269740946139769424125050045662348728559607218,91354825546755280050629423122611696372156126010857,757358928180329737004085793440342001573185724294766058,9220259513703903026156075513402307033444009931020564307438,28272990841076354135056536072386214294566150210106868028342478481090551281,573443560539777010882974419262180341503638847412243956017985717857376849316570957231516121514829832560127]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 51629182280677508812122595945667095256404742224262518360800651009128767267968976982973745714973357196135654700221415070897092994198550822481154297174990124079354809354993410489420464979956849075992603165604070682557741454914295137894209588927830394318104510704773173106603994294979182223634511293174692982833699768786032396284942840747404880060172016800944602532940702113416776498409228801171187007692202814878437776171083498383715784614968923864625625369090878488153207653907358315892714768570062450574178756067333535526623383511004554224979150969455895804551221472918064707818880711695583111586457821794775435385951194185769430147231377000200942906857920122445057231880457460142138097795535940424885931386533942986596274956888928349640812287751311587737856109622687799212690053500945154989878656544551776097367261482495662430431782942767822972950591638887909933619924868865543419081977438782532997220290026795344762859450094330876515166446336567599033209873972357582955453169073720863938251986882791119360349979271420927740577627940488004708766066972756169232749173940475525118647773151236013850844461502092897210947956696492665766697026991790668843870308885902434798228770344362752372617454062209479180150409011249645786762454298294964306842200770188469746977710063328039788334223497010233202812168024961913614367390123096568203921647369684382288988329038501604182357646698052025823878583867578269287011422838763897105201894328057881553767774271005341507133654707971362152351237794714707728359224890042675278178638158675435571471737634630918397289530716114994013835146756319341949516692676010241308763462321153278700035129294395766909695331129897215613604599065345568743744160950024258436109106446564426195116859963188138493278118770243350970568362652846277054268265664175488614495818803725366708921349666049669341773737721973184253537244438245410589288623671587009506486091545017929611748211664809283789011923000409494771914394506217117547576583532486931695002086858532458640211303397643122685292441452783962464046657521897814162686131502170699841630827344635561602970221853815666044450237966192946516127227456464897551103302491112716691981772944841049686551605509178450759251994095455830579327057561325362162413680369624417564851053489649055380615307509058091882083118610084146848862311836820441368692029564521926757775035461288057085259024520873041887744917872883114828642670440400313862211028246084219120508194624465616187394188991444546502455418448424264121725731442857730922767994927979474895282672788458825707083017612921357543916443736372120373127498407949825545389097699017686921947860341345252042377440171943565388253621196485053413226142431600196006062880017058625569719112097131543525454571238221054330988161946523153400742513662250387332253048884567072309911821929982147308894680047699207131563964112556928848764848)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51428270635706672396207053948926038426258303519520693565660977,1065671462589152694146249770620076824240786870096928571,29856974723799454148540266781777751,122354387746418595141510224523555665301029104440717661465564000189118146330815392669016063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 47058010504192987873651587872802605529529043409870574537663299916564143592678372293389816606256288171610575294735870942758284106395822534314854693901668145812391782196471254860788338164812726623760140580597532012780199860956370920537801591345639959767120226605242190055455316989257494740064185222433186338150389584020644749935762248132611538671657038977090356831270456531626990987911337331009305132935919749985821445499143313198193607835663379526576688340602040193718319152211402686775743610943092573513565701617890067898064159002598324763054132606314756564417091600412025978889466970500992168510482538256667424543996281932548679877763620431132767990892656199837156001522767834088508049168628036266513283091395886136347512610146122188157887588558634328249549050253588999957364060164691777208656326412794381902361170494186021818498415955332311162855872769196900163028359002418625184870889092112736227188345036944008360877401878617334658203151120102817260636115163239638776848300413717906036628283272815928521997820449862820010838924025290146504564222613626857287925880996548012318010252808714983662617130221000071902810866910398234162025859167975729550569472052092091048389891349115772674417251641781783552339575880935799205299909866781733508272565163091202102414272158010655215459525700049487610641026866810232266620290644941350286863532465592134321739918213587959780812554042723830128317895292244497603334023900707655882895960014806481294853964527446827501224353768087012496662933925199700783167654050532134409223769237894336341981017102818919077586507013492363716515141317925537048823161089315945691230063267641157661268166789016473773384696594971771813407178064190206010610913102077076588182456885429287205798724804012900196559845273288657809443456711492356749630710158716443802884665335653440502699104820807004483707605766134690647426826015158001930159038743574763691419758861265108547862933362231408608843982826151980119166107784833068694873620781152266154737427927958472049088344792368754837637328625749789111659386342457401681791078916405624537855532269417972247246090016904074257941344588095876260693795080722543657267147289149417831184080173483012315057638363377279051993887112360337834719182539929106567147830038984107639100422617648297752997557323152540601908744465468686189426220385323378388833073490914374500603097705185248138560864890994434363995855882119135045813315801271872762378834313473243872228739491793367504165099417893692997017315261125292883107787455133857499849237663829405373657653355135284823754830756527883482158958261648801985645226094630955023348042019930123091114315637889166933335980258618709333383803318967180034970278280493987740701789670005891476273300879623327826247895939644810453636285217608320361460102936128134932018054982530987622573865426354909)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766340949726839567986589327322280445536955519604760705,19960278077684647973476274214412420,90623807091908905809906802325121285100098200412500,2535592584787088871020418605397,3723878399419406447471489753430,3109856503562993133414639051096,2505867516734332337680407634265,37783417923224175550811,10304662507381364878620179015967070,766335836433808616182557345210467535183934344572707171,208698694095027766174269825507474252150,257527913670269359289573779,10304702164988673973479291074093461,3723869934872201469844639752598,85080734143383199721572292067951681943,379621450331966111025308059,2228535090779595582482363752861,276871021986040802896421280,85080734083956028926662957472991420833,25962682755250377431154673724072354,46773449806549502104435078530350984275945426690467,57004273538212893799881508569539671062247340122532,11330118039870736900258375333520554983353328039,257528208872237526721667496,212686865177167964631703080961911333289,32026394321216353247658,304677644146914148392280491,30107896884559181423020,232141652194122239212691886,484802275814621415383114163,489637979093079932081938868,479966572536162898684289461,35422018535405177446841,479966572986573441640571323,34978377824552023925180,34977837320018503049661,1306838495002627783660961901197088123167167,27451890063097732702658,36602159508052907958724,19797454239743702809986264134230470,1267794471994133433367439778248,3109777922941762106782305296841,11419364609375695942484355215207335670798229964,103688871230718832227111657741396877775,12657233855728945638843095019823568,12657273474646496237167986518139345,473921944663196409300656594,479966573761269555174187475,484802277039728071873012181,493264757849096867300647382,478757648013721317204173271,484802277111794463077704152,470295167276418912981230041,475130870554877429680054746,3921982652971325077480039915995,12657273474646496345280767196275164,12657273489155673152846862868160989,849427874401927088030090974828297410453982,103690088333706640049269313795533906400,3882368573485152388556256059873,103688059746131525625097905165508157922,103690088234701664036984491982849974756,103689601397445212166333037499316838886,57004139652063299433443398268718696713600031924712,103688871290144790111236274634217103849,103687086091419629838320589221134475754,103688952370260766705426626351935136235,57004228925830801811006876685627080265684428038637,64484617644553963757165996996800932761000234917052048202408430,57004273538212893799881506151097591940427826471408,51428197013063352155165575788923319332032180669773099129774580,25680894312502955254262,2535607094258431808755455009272,12657273481902561029092044146876921,162184314865784846490311425783475118589,84415795537810231953065727845861859838,1747775317402085072113234623845557911560703]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5107431268632951037288449495148669024314205382177942106085447179813123392294813481182074338334750839318453241744902381783713678844310478860437169450090627765528185796595869099864309242137187019696659027429461219812790110757431366802270113390273445426653185633651418788051020131298503371748224981138121391767138095706931382921352024143342835506319799689833736642517187831891115091379478243113796611549330728245299304640687688359633276705556613463015371429534498448616466402379671160518792429053725438707140713610091485402557703139042449943807740472101827433424437948952525318989527803906049920415225522595723977870170221564410609223953381357749504022564586328403665042556220147475045634289312124739255922441134751475848563929718880182483177362566573340437576972387458521168032837898011127461471221942761474994817079580370823410138135608077410759034037463897312971442335262998020871500034694920284450699157248731027031605512387188014698334086078797829951198029166427280423790310834761472143714391566722837413598079797998918200306234742251340870190107373817641094911507633280481391965397560946201019615177174521369676978875817173385973836003607479263881603876562028888302656954957914183741576977612761995288607521208423508334043873711749178251917467479918196834796456633886905956279906018172241240476945049364456621133366669714010021697085864847936532202884612909041856791903376324874764967496136263304802917907987806819119380287521263760515914345591430534424159167290015974155109605642258052417810256256829373301746755408561703498778667437557789976180848567777610074594668569428711240542377166531583234306845727715662755211698292258031845404380477396787464605239945892548580866650435403870400202716029682545753340134477118929995689448586490423657181040952155935625453066593116216375454726560034338797439474153906551917533781827532505297091863758687307393562525093168949834376288565659304919791853949900648871361632027337148041064448169962046901221417149484839629825955253101841981440596773324350755841506754576656749151335692920469354848583309165719478470343241517714952969135036491987280832787597308489995424744394168622051163821927118215153585581793548001571543817667706594990556755304710390559329163641355334532157009250151477439253070063672121200735857415844822897487113620542465388250990705988400771283097977103801587296902974553350835503081148537434225821519846158096226851649742944351346412364964607255464324276634338842638347297060605204950673882099400181281543650445356093265042226513437345492890598034133907250585225230699562429169314192736699261247569828450360777554290547791654673490321604082290328204775793218042538117513196003040776228236122357558984579033498302007415560218327290376962903162078745306322734117521724735839196485101090277562108734994727745526728474812749826980069213857887460283472024499779050696364691094541018092209999343153836756059397449312593084611124030180860693777693931888090476830006342202041697271975778079479981717647507567673820659544178278368066182496349049690688449037697676420249864176186684151564379151937395270663638084646887480117867823688081254127047941772737521382578905880832716585731512652)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [424355986058996613137703432,103688059845194539375270491754937065993,3109834742898240070094595465739,10385792149422749001145461331370512,466978643181869267181362149255613592270372218564551205,162184639830034396645680959728705970727,1257883702847407281449993216553,232141652194069454333059626,4103816290599966619474029131041593376205578797,103688384165634261921698070579078373935,2535592586705766480248910160432,4576211425201857075,443698799244897071137694260,270822703088575216857522741,160190148521906402795225599551141192249,218839925862992428948922938,3783299521305050683868794790459,19797889998264751588655474400469564,24339961177118580614623372737946173,309521760167592153471820351,93547479546857567524520502967971803453072220234307,85080734083975371739830841334800851524,278084522940441689919988293,278084522940441690993730120,33945864616753132085833,37487819466751489385034,2387027691404276312178948973131,309522645737445873887748684,33797732176031713469005,31436548934596890370639,302267762221753456221332048,309522350535453520957973074,4090307440055771812398194139731,1257893372483076767402978746964,2535602256783509215467315274327,1747793926594273654987941253083357067944540,6958524038797704833726093827901603910305849949,466978643360411378937680118171903883548545946309501535,9367079724781137725978675049189222456799424175062115033698,11419359170177414538009393241264901963559871081,1532034084697306500351363875815760632308126699216235822644808060827541313545088750346511983213,10304583255039596334212659381969523,30505942512520507894598563736068724,170161874024156645487399664299275068021,5174360963117194438887455758878790776087782009,6958524020185835614669589439034304839029760658,2387030107042054009230235411092,1312271049091154754894178213048490157548181,10304662511008142319449672326226582,103688871290143580890268754824078959255,309521759861331986184184472,309521760167585556402053785,3783299521305122719464814518939,31731660751601301824158,30505942512520507678364206554194592,36602375933722696131235,156867484329234935945228256629308138151,280504588423245939216589481,33945864616753132085932,20041199720407857851492659761128129,24795018251400669209283,276870726549887653323350725,305892030851352330064143046,2535607095143641321729660592842,36750364191107796837080,218840516320954376820499164,36454369571815103013598,90258610044997578042521661244591799730719884714751,340167534707482779770362979939625498804315682679550979402923339019367306109749,1344945467069591169935095719466237441221432,766338026723564906180752702052192162491348515088638889,231612120073774473365110830817136601995978830876030872268992732689837740401592,1897361057902097084671161275199508075146464148020547365115341787182452958464615371,15543129911478994972769238366343651927417563817914969369073097982009803778340955136991,2327189430696293694024197615807158463256257209373790611769069349464399144377164782,20446986571438468216466961276478447,1897361057902097084671161275199507709726453324899784868360249955775300200890770429,138254316639758906896525792639549121535]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 533562043654329325457917344613541438546139444137193871457852801572146203722489559527828023943437153668324219976724031802924568704069974733923993547181646562908554044230418870799223468550928315537555018480062083148427958889614350297916705255362475564057874653393178420118808478699181365355658829359160098127170683973328037327576945386231575693610068613883740395351185650671105564247278340887576594898074948366545021359727848070560498429513611201323609715582457932284067741015731533071555374785136038634777896546704216397807705715376452738061544267007763408374186879531743661612704870970534093521444408010322414102474127889483881318914877787326943967854236747580775657394451314174340415375557602332222246158651681429272772617873307136288465957156149697990851572275697411707055327078569154837575120864966666909450647653794143547307461937893408926852180887679079170319864537349225296328745818635433855711209627456898872885296832007910302286579285608681480198257162719375737779361671131859895670112414302284097623737957765485432685085644581262656690383217366643372823824868425440539001014134021326862676875095563017507537840767834263814863477724536800820803227135567218747342122062427531820745066864793926432951829198846528351856671670510173596047865691581027973735664533237571630680322453760053214588126242189172434327971906686860406447890674896886473997185037602997316620350953222763543783237285959019169187122149674745649403875363155100325770120653125965633192503150308351619790287012901063213617048817265682509307685880231214692056307863450454992574377278063297917222984239141716380730578198228076241897768316848259163910221648355784279984617664974781557847247129882757815100675245337832065511588963592332446970086340539011902675675197993697848196757203263774242612152770567335748800383249092661531828484405675024933465888654369702583350925341447934683652330405123052323504708086443047625568592624875851834233296139365882978614901248009490592470377338838429955281987973867808806087153780791830089709624871349617216505773473449668600316681932802291104447346976373443410687880342830933453854951250967448132573277944269347280298333596391250878118593214065833576165235132642147081942336223688050101902514412952582474124108740213551119274682322330349413281943721896887887740662585961123580386917438742860882864751407067778580615924712695624515582830400453898587393431615399159636328918741818295488186734082923147334817131182769629161996426555032011763441461857666320179743164468167055837983371393064212879381688880341631748812998983876075127315633565017276517282004974479628042123987776333242988652154232428103037638722313251112040770212805328831713101402383344081281049525481906664175763336822823021084181159900897948650950689765748339562551012896365691608967927078331229274082488547422297549185240210711920767307674499420524222752335295332202904149402885503760848973569517800471319086982771057401960406498937278446591411280716844554802826802464419120699309667356441633452299092932078241397314369445605105280072959325263597016252570967253436056719571467497536905818730086011888538461653039420248471627662985)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2379064286674611349573957417091050645974560285429883522584359546514237767709140090,19554055420979125922141711228609760,1812561847628342134795824014605,23193396553385430748458541439990078580125394329644305938392921160652532623932916639042,103690007114992160581467069119713912190,12657114950614833408278631129687424,305893801954967168909976965,305893801810869579735672202,93547122402778919211517663824729623865652054730123,6958442361723831200473261129844221413451244942,272037974930653506043422095,34536232493501968688528,766340221563206829940380081576651560233431441876067731,51428221706611094978822531048712094560996318053645490336966048,51428221703622689996435774964023723929788721819968567920960933,20771693319792145966167121294960038,2080055731869835063316160683557780145874345,3169280050826692269940902634923,2278081712621916259053338502572,24339654167988837840328397263381934,28272141502371922865612923897249399609318168640926766084884331126493947340,301058098604442262080202190,2278051484457920588011283555791,305893211515041622128469456,10750222466051739950345990006510078870774752725,309522645683385090199987671,5709682305021128614982271691762444252172264920,2505873561363520493799443670489,939907784882942610096387956626444517664911505351648732,2317700629729882789373604144605,2971186667128732985179490133470,2505873561068372577624974566880,3356918203197478154872934906616280093588218307211891365318928284657150,2466254644403037800095841920511]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 90737752716190968528502037411721707560735066101667679365340612008393981299822838818193084735601657293246604041137131751095222485808334464981708831641430720561364955113115884512979982683418910443658271076577192343136791602984782483859752092534711275125433743096466158862397768553075276811678733041981112195292222553770098932258127911415149307314066391736425148521496295546626564583826862605766376481661715819946426217610079436667788469679588107466740014311965655467725829993358216465292488353271739784884412678446405358583724688669351594649213161151812141970086671204698435511121069252618597966134922744008984092215252169340745237893465209450940458589588058644388447852657827965955409271762292996372998506058732941557169793852434292198578887879943115690154941319680603806532555403689564244466131306496465185064228683911786984617530896382160423076701530969336247313814039609154524520463392263382422951707152253069394531360075425753832118732249861482146559144662516662423194509353232408927237302259631231264637295360116512575738700300030007511319671496462965696060826788752611792368684196555937722082293500466198242435260131744507760690253002428355191882468540455930799712953873589803993083800536616844611877364298865153236805006225564670830360866725156422110145095401051510614331931964511552647321784324493632368167469238404878717044672276420921456912213516745557541476196175473483783036138548836421743739028107848390443469966082384431389780513221132248005757590789304982931836292441719895023181111084214753352400829224926454764055867514744603284902277849883754257692863659765534497477272322977939405911895996074482694569703432768053704519859916751760812352059074874026727573378832260920322562860822332619953986391574726125147338435703925176028881752749009068600436740275055097108509447940738209899617433021313382993069215383677534890032866652492247739068006500223401461689904634883164175745656432231420854513125477273963280239555132210386560444973576399742571090677885286297342903754701348490863656130297817904472841216518717613356384906167905438522483614138143273507531922111054334849609939690980826266077032385733744194996475912730188180156293083882361417786821334485319285947190787474212503404517060430724097515564876425174515605240418675898588187419375828295166243441431536117527778027931279068799294493224297986057345193200484517872115591211596622468189995874071803617052477759779203584838085912733119558367123785985247943782151748622542702314361181751985085916636914148828649521975653428203408018847185339321693559395055023959935699770706252489814409060833011943009819922281516592242552696531620426780293670022396034512166230632385666795548097623062051728760878976841947524170870522976379577036372880210503871171854188835517346061127254442125775695496844065550981927684391749156732984099165441577171630074224306611074636273764947292500492044927398753267800640887950675776)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3644650234838872595242509936129,3853654164139115989286189511912733153389026820882039924531442594847286573038823610908574050288946050595591232963843008042,301056475002731200464692780,64482214517932279534014322887235009916750632089169926948791866,160186822008662208479950463254288803399,10884075907328838984553030326878956021168875094,3451289535065804386305717483755261318293114410517469137775662310762114,8207670698145185939020286373785741442686002822,64482214458046516383335864528402274546537848078860119825655444,8430683597971838543104213350704186080671704745,51428221532992006009387309522475724078402281201894079821916044,10750244246118282175332814375644595147787610005,162185370066125327062785774926550673305,11151712104870540692479533172918420406547654562,301056917940763950630971300,20771713132868991068205171606431654,20528155833606477321803828464330663,6277847101230150218811080882386440674208249336198773745584,4817527259872215459177427962882503084426274741,2535607094258197599580035000246,138255939232536870584416698647663912888,301056917670449016942241722,304675872178458608581355457,2535602254126907819886654662595,291385511113531983544592324,307100070974928881267386309,291386101679666072031995847,17525953113524102995263365086455752,20771653709336484908436209896662985,20771653708127116889442941924157388,85080734143383199721572292067683248077,301056475146855184633571278,278086146560290297763211215,475138102579309437428574160,27009258244327043114962,110354346587033774409510710776866018016647541663701,20528284579370858365524937439848410,281713514260804591441291228,187013026184716215866599435162365445764663336297682768748021142777956156649446500729661405,17282405734701847131815417668839390,766340952447857189173187933344796138224126067976579043,5068986693193749919221807905978939247079094284745729821707893155342318,103688384304304101750303217174165956593,1393964742453297673096849418583437690677241,2109668666425429129693687064570,281713513450128059401119739,20609424076570948671434058542524413,256315298033360053704992767]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5433953508551072770074662704332457572384886095073130446513776173175408123693974294727896812798019676188878099074671579335916247388816566420666414173308568916820274955896969731102995515057553138349127322371889898276330262516116794318418285116164252633693394096795432374146894077847643140810264981623662473845753240723759076579101912440815486893933951502667229404771163994423425523583088388458961406825829850664345745777963187837317434635939682189687344335064254181293456520771081161532984944445770785220991228118870563062810398089632685806466086019247363095045097188010120923531802268288007848480763723825669959946649251463042779746982401606698858266996250335129137221059114755396013771549292038881262927299825173935794986321688674897920665737791797625166058504630528622865460194233471128550295984328819399435636382271237930934677432601171690611066076687525561040314917369729521708913417239381569187931905997915275749943558573971323978674944142090226995198903684616441559394700945440891928500070332397419670250524297193351573812013519613269711462264371272138628368880912800681099249935112847270983813169979562146990664757681812759836323894468735479737107876421040976632834701487735725799759214440462016323469955494577486903278652298114762119970439282166658178491355613329112299845925231666617529785296793091660684590166009920977573747680739865405621720767621293900294797247435933250443996085933939298985955065239559371510685634978750093334168435984840563518003336599934970575756287490540595580940636833069058465613485132702922137640794688977361674841854070451860740699993001811301306643784127141199714275970489591283407934347694625419898555017733431925291381951296870274289300679564763048263866506552303293832577555926796708176870089189483547460286034937259142516855699306021293947950600426744376708522877020039209071886638635370609707453163592025972698393205997927707811929843988737745814717186301336139993688103214651847693701984945040488179561869399204885935884000633332845926026709109453269182430430546481936736403753811484111191150199580774565835597810178681257701239329889535667530534937313383832183376493938281152981581492335668192051148871320089404074909072342556176344464646985436364181516076337912496525376375671454070048278533276424178773465926513484148182022217775390837792165926415528308488117645250432993624542045748085145089686597229250353889069568409392450879846555430596454429720409323608438275653984535364825523908331889619422063131348915727406072654730993393822255074156000038685137073456024701102666252078828653170556487383159783873841341633020118264615490808683491324558069171162086271503236226974580696041749586516181747379062456495731291558682884243444303125829400617636296369766959359546118025099982951117248790559109425596806335938713602911478760593365938628626330545587290673087131227445840617345127028826006025537548015969185872865450180655079714109891311268799232912389872523080425136633384667439920395892576924684127954578115479683539344425238)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1339503610007627072013936595973734365276170,1742350739330183676772484214919250819459085,16876945707096785960011804034148366,170161711576683920953522610655330183185,25680714168521618991124,145067240395663556994793901405203700702591500986392,3763492480381408793662777600026,257527913382010391804913695,3356918203198459035838401522333917042090253565975981991352130159388717,766338757474383571632212021787777816194738260657711181,253892851867369735040196538474715621456,51428197013063352155165571802294364009906700557115949813999709,232141652194069454333061215,1792733045892301342635363018848,5709682305021128614982271691726413256130046050,252695751770303437095184494,20771713137711483451037746409121903,281713662087026933195384945,20771544757314843635095898770253938,20771544757311301860233746536343667,20771524945434970015690831451531380,20771544757314844211556651073677429,308311358410126099634595958,301056917976665192489953399,305893211514905270875465849,214005698558268983091275898,11419337376151220355673592635382968081061914748,272039155179947862596135037,214004812880342075153721470,20528096412485771494564612201654399,37487819466748268161152,170161711586566883625319616612779567233,170160494612300654287818535987422570626,20771713137704694238570688367437955,19148862808973551294029227214383237,24794459805046875269254,20771693325828362285941382225733767,2287990063621260684822225758344,170159439808130005081723677524945152137,170160494651914736430394420322253023371,14848516578636869276147643461806222,305893211316746887271164047,20528066698291410448799584207382672,170161711616302832010272564031970486417,121639047822096752981708722258123303059,3451289535064602900821116307085874464243837543226968599731080763680916,133602343173076241133681646658000922773,301056917670420417828759706,281711299840839214254925979,170161711487544976157405463756336408733,170160007824566647218889034592257190047,154205377177074333361311459647379351715,1339503607654788315319242807346845207898276,1393946130421413285757331802786306636785829,121638804423277988847380559706566043815,281713514260775992327809197,11419310162205418783192075104386842215089842357,1393964742534457083734110066515359269005495,28272141502371922865612923897294017417315509944889014344408264455893166327,1339504273648138630557972653616960138782969,170161874024156650062336309767319726338,1328616569487384284585354351132468401580295,152214131628957225607360644957978110219,18824344281913263342061810845886738,305894244352561382026782997,19148862833158561516751496166648087,11151712102875481754225940263337272981049977112,1393964742534377838641763864785923691948316,93547479214702095701487928396221986239436150417694,305893210199757419438811423,154205863954912074556499510133024237864,1328605932580462032523194436177461393631537,1339513576864816123311208301865100668447031,170161874024127635694605184320534358332,748378730879035603015626255255873269358336927698135365,3825489046408490016249500160089527118792211530800216025424,149552997923518875142054992592608569681,6958524038797705299195175376663428960340191572,170161711527160275048301463429152909666,1339503610007627072015264815574843013343605,57004273505537809828649383891448771517079188547976,1383071054008045698544621681007574316362123,10385851542738455350479259406707098,766338758946249090282930756589546831972944750844979612,275659882106515650929109406,276476104060756709492890452106436131658536295487550092946514520499,3109858921414632362676747086260,231612341010570329393925182320409706502707640914092398921411532236036544276921,20771653705709264727734553343306172,766338757474383571632212021772048351075859843020368321,10385831779219303918521697246161346,3451291182177495971064184073162863618213336087186016550024468967074281,116927624864510736993825056350118555644970656573936,766338759124655051871175741721832578154131642892823025,736398070671775844232491820325453884579403231258126837,20771653631957705677108102877293046,51428123528107370683891408253535829974470776458045983229356541,680633861892365313231157517596746505824767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 73446050751430792416003986454366835788875007270388523228651047881654183783996849133876628153314164384510068357064696380337676189348716358901265202063817232386089795539891997396100776173918630224483405085275742748300686484967072385095875928106624329489472613680440800711266708479033633374282301027262041158917013296072597855087533548005540786884125982982443842407340003025032169385180359257132705955199772535888381596479098458100011558752212650985253816745817307918083129773040218721096005603412351891270309475646914437443944450587414698668675053033094755334654909138064201049577230144966834951809523947190852893611497718674111248044076738790427983634103642672879978061534986804424898900782053056810107779604430607954966687332213496719917383881272864382569239285248756536690001951716961876208799920995160139350835136498088802159094944984650231989367247444553316974558432863305070777436578794547764761602949022675566084391219851566158917345431630386317004733264569033884370250148992120671431052518921329670231081288506585220419362053749052946540457440381524392283451845022837106784143507602261081034567755474160955146426220928277938189485045655735506478094630752755370646277140897841532594810362051004402310871191418139309620133647224947470928611800053338760270782179902173561797145235839474487918645433243313587707247309389831234920679193310134635231372717074928184139265250328836496870645194614862693293693130881226945459812143887952719653471053270614831096004063276597699117558664436247415062404640216415286084431133675332096527551499140402137500882698837541406130222453138039113938357310530751601134825467605325256880291002290317547900296391731990101604783722311431296616274744550389699728316466480133943445110646942461000895425155194440902771276397740881947079189394103845006130644245232281770833786053819397098988693579189573953301269758074120677384390336360771634045228033489019918584112388842128915565110832226818182832345752067690401042559144648287660379439191477766812532665190628960906078676213078756781778916213807828277690576597124798601638899252253485371022016125405623901775437402367547194936988365432249530218650415361920811059277479868069244250665227355510350495027074311567677951353027862532093193833472770998660953939856368660988873331795389376385347249313179911928911961171057253476584346714039426557526123489134368187554949973331054542280333235019141415300415679696713478893108096143054324285270429519076066721468951649326651885027607413396468380194963862173998985724087136488500595340938315503623513931709813564127833662992967028777051275710155074852003972120117124324351922518402523166103353762953733866833936347200361541612520981238320853751459020767098962036711185909884578741799867211993319316143656751224197392230553979929827986256551356005500282913366842692054840475995685995206127294022659285346530266330917389219246473989909119723201570579720045150535887286518560013928460227831802994118720031325529222089306139520629623743498269932579059242469582384798006855371686440302713721662713864955248466630272559145768287326874689565684778788451538731043063874364160645987052056764783696960326177716905519355742955218793161719931642696617730237554308816223240893969602336849095169175058529674458016168168933771200753935650169160960587614414512848155112034231210301993830061146687986945355661907185536161778016114)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547211605759713334010256563970745980939922188977,218839483141150066235812530,20771693301656340156369061024770743,3723869935610359491758892264120,13387935433875832556132783310645947,1377615232749992828632104732387544576961260,64484617845106336140683013790438803726895256952528557910567694,224883225155999465919621903,696982703330798934585419044165379387534098,60665736656825385444357672150945432532292047587265270048238358,51428197013063352155165559170976639267899268320133856352938778,421300394028676817375292564386254274201748032610003114130660010783,730414683503619454320442093911711269409519822667918112,93547390322054832039977499258702777648023677578021,188614860848215382859590438,85080409258360598874534492628937648965,1225138158989466625163713904740145753369447,51428270572849313717830769014212647837377166722671234513775568,30993978218240102020496085880810450,11419206700410919562709429897456048215067339733,760352082819545753262522927909490123048424902096727002,14052488814081539460639457464252456990196914344326629738504872992686061829956957254832163600083967]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 348878820177542480766300874279226602013210991287624744045144852978504890878285826042475208318601611694201271515600030601611815554250011570610991766813424212041989008552371203393116529952900926059817127115430416166590118135588994162053667561101780201831572464224422032495424314363350348179850918349340646844775726837805238366200549400026553796723561695261164566659825458962052247948518914388580643543381373800222097595399199966231367968089956278866138335795866706784426513644048523394416408831863129802489372667338462043524321275772593335621182243145891407093674651805029649890141067841295985815030222262391600578178711064436234987750386024305569999146755881988280870656437906763215384331536656987357864465890835649712238764857677013288929803473985425683467898865864481864553296363805057278487611348121339131465080616912737631051836130576807634751312901041486768183389194803089503607145623252637641092650949982256746086775666249368378857572114088008946903421334790452209417874399632850809477392561332952060110367605473929066387986274143125208671625515470184540238716298378700989166238024748549999160140877699290545198755801031698945919213302605531077741524411874906279913053091543309987480414368319353048857599058875364511476970210284688848739873110105120896320221011250071460255741547560591667996156421770089940682089139673364311816565306673254628887460632170831371451147436519745559142189859152807004325158558387008247960371049700257365686278125343269143780347312540454685753960099038580956265842646751770812669794389402546597811291363647824367151751557902369895396690773501619395891935885461298107683831711707901226521491728191645878855039405673964444653669572017033849728537215657170443427076574447646315859714160759817210006310149686447403378098285115830077463340770145684510559160914212997375684337543342548490884062217016833526359208407602649876643616825945690720459731488329221975347112144488780382152570174261018201834639648416919045414850239957971401150187178300652988512464660394731993656745437464721356809122100233667813171924739469345735592087549913643261885893508764187649939847320486291685332619106313985154497830637983245889520152421063539374342240517849134205417827305572271285309861107329877647715121640811327456499889751059536088547291047665789775514097302258073692959628812887145971418527287423670493375374945287330735232265390404801387018467014463579220747517528464795790606430564079753386590077219965825361060268903147947756272230644368441702256739473351221645768235034212365276652680461449400376861624710238388808497173186452321793879616042348378268303975358806926632667347320899543737129899252431627954970356662630748635808628372531397839196859544517662506987335352001594025499806533550657825392666815734537119484659664242763409363837142457222112489637853060851032125627983332043808809736502391811359314150845)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [163513299462750996900559411380600319020,6277676490278754709715792847878961613608821447818721766554,57004273538210234613723189378965811430782904708280,10973213565207112969525365968790493164557184186,4327328164100861238906075286393399347223397990820352379760022752472266,766317930942230799526746045143581713211223910919318732,51428098933348736738278624239120205871469317174059984321653969,6277676490278754709707150269173615440480721328393727913170,766317930942230799525772489482599496262453799144009007,93544669304471533145117018657529458060366514630003,30993978218240397690968363106184564,296213834991799473751567734,33649671702726923136375,10304662544865148926483182371777912,6958491356402330528286167270128642792203529594,93547345410230904517749075549822229212151239552382,51427510455061044236957016627947489599009427296953360939101575,51426725808363558581937329833470328408739273926817718966562294,1339473033463585754065522134747742223609339,6277772272346318876581667068841177375594835713866802802175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 860418109588074219141362040743041661412235369236820199238178923740157456240719193689872453966172483377020919831176617896812190080085217102053687144991034285164574789506131142899661534519749227141840379329417733374404958584318534153728129041338083101447343027570775004947873373115586794002055402954497796454207898113826008560116358137376948101627998473007458227781023932840316398293198030982915025447219040457755984372551343805018314284171753843980078789729838739609638454466082667600024179768941525672841545207810245428685349722039641268519591826601107236938833920731173828252704939873018079492860449142555731903474470428441564207100831599328480585011095093965534878772198985676582350427112192167963299308325905517521170272307765051419854516084095518764876994103218627417673440224703208026727632235658997236555436600612402038153450093206778005495826732004889486995054886716591759321245108698926620148725877983015514939969895997158569720375349870543337931383945797709374142319139634549274865113172834552406998376360284648809634843102706498734214296051915290894377862433952979428300782173736342019845954474683061565293654929113118547042979227398868789351984730017835936397918394027056462514003429913916848323816013565091511556030220387453653087849111961427303574079440796630921421011273321464768193761156676648424763436155999018713964449588955883392067613028265929190952119534536688240790801876767070613673860700044916945642390185272648021204682549848578829018446610279617751544485166979208054412519822769014546491119603451633036753302919543752297953565936897677058740562754943241219217324102807365597553765404613406323461817135625790672761163841501755032309273677332870181580860212209855833793026428881292707644800146453263285887880259772405698394666947567509637691370643439430512305834007865586774340190887402243037722624097439225793946301382626430659141150961568415726080626871801818801163929294391047170243298203254054877683524784936483349484487809786104508535923320661646654643803834834347210160432157892735392075279464074417300367426763347830078885405861396017704406421047005582945294884040053847596742678390522018480724703403468382203800073965024184010754066205849352895507802673260094274827710848086386476309812696291962541463569614451748146598258342078210782128351492883917773050117943480313643956790923192834942560609700529902021554165384966100731113731518044866395306462278629557053994672852436295866535579750146604802268753625725314183646801629523679509719421738499975773963420827153200072430911168954696697871326143059853789080222255821943242342428957244067707070216632190414090952426945483760734459287551782583709176519676939868645962353006779542810369318875220875867859634578073377519854395681418334379533735936264774988095989090230166195092016769586124688669405975664950356917984245392682922482249142796690261965)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93544669304471533145146767911034744820590168649606,51426725808363558581937329831361007348112810551386896767791103]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 12889594391360670718467011896038280471665328097475336576693097422397753978751177408671873490199745658854885661227207681629551623223825468270830324501987121715264652049461527289713506963575447829486703957238122185739738149758456997665196777025041932554060088108309269130708566976342591288697230581115625260141638365835636724173722438671826566644420490590379337214628484059481493394313836587901808511633329994091460549559056041359735467953779259460911835227209392783721912553489413401616841216208249495193386604272205649886530019389517097144316241027602776821150189718454310485167706716132931225407801362125522252156755363080196948544422264649761380130782065170519256591821821121064546981370328638692650109610102136324301840533252550530559890849160203570323346729623036099036946398243145944233357116324923462751547504750036438015098116116534143223540989802821367413674338981357120316347213957832315097199282136695427110275632655670144350807016700967946681156021833345720311402694927209812865059304178328609122571506764114312648989178520616534633411958146962397830130464612693934483417347941677731149839372781045708521555714329384321832056542407018267561706796887164631947294184145316639051423641986535614562422552694107940079059709438215497711314240950367978794886955190309892667999740258072633577016053208039724557165412921259933893719821798294427085316750313030087549603316264424360949690474973332421932504202115112412981055656505658044506655046479121470382535854808314028342504837978021551264394104343037410956673689944429965096910708360255742435602355208418977475114462464430183123275596343599346954454701586644237530388833701186782411871292486062746906014471302571668296018624822469455808551308287648645421620866645215858957089228803244554676841754122271816546089682263333583851265033853460239051542214068563362324593690106393365732612497779981808659133056518612703569720218777753860613093084897450829913449552633280118205207393889121973830971528486018171768516495617449875619467501669520926839557035990022063150001638760212426044188156424873049264974769172543188994187874445066772879626826712125703770892106686395740561318426464328237488524223678318427080622849475055237706117803982914284061205641557374588644851374906284693486192403521237060299965648294636753055109384615796167956830193504046554582634658337195230427008716005577487963800582265788539038243863089652850326478580563403961729688908368100397974054820394629045936986374115660940317419801992824553066638662033902375180207179910820049002511145060954930144624855694002210438564685002173501906195643611035010384743694147356068723816707443350340023626307947732601903916730805061199000508999235579026151765797800336233974687509806974216742233060348619837543865370487076030)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11419027014705997698378533609495546053589348385,93546096568499786802853149541482159308897694658597,305890849016480795949150443,93544669304471533145305224229127189637671408251199,33797732176027418014059,36454063267658760860013,37340731962295464112494,272041222278157823139262831,288967953577278221186904432,20771663611648759500126454085988721,6277844108074796965121902372939411763989161946643138752908,6277844108074796965121903427654528101176478950200236192142,159656301661703505311415190927922928715978699381762839467716751362411261552997866633310610,231609027349946754650369081156168945806683027648095954746071969373159101968827,15543226250495252555126400859458454202586492374135311991699174396910552368377081246198,3451289536271081610999374052119698347075359509545673045674020553241087]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 36557291276102234097408220977578629202480057638596755231835383848114409617847126762809065305366071890867771142398984810055879765475812936246043644237347980302264990520599621669548645414613228128648224551072615074918020787726436188598832137941532666497778380408514431169278707741496320301899871307069258738734112083832830798113108018338565467538925193084837009876378262970484428973398284354220177304330735959463256647318227116244224744627863815061997428903038060435779664048672996687963478431261995633585078089231723609042713039924810953460448207731415097246494191812582709826462632409062758223587211596539233159606617157365680489977601960727942729975416007595867791552283604048104801279708372722522820369178764651124232712490423443677929085058522994446284748933817564392408392600900028983737626877712943273222803572135242523906787456598904208741521107169152999993043156982067725400455517986844810878482494141912073487831262965521394441287446316041540961115650266702132798036820662574958736423782637935800899065799752430589328202809648895624050184718262596683215951315009303551716596611400663842516959486438957100102558047002746399248772915468095093314919831833898451611374294308660958870889481814776208796602982922683851338346555583784794866721145294458864341605280272438387222414369128212338135458044209183974226135211002041945054358651321600207451032036972085057537928766225002403172141026284775597186831120173570435702587535180756400968736090899730296658038026530979043659285939220565597087518273960103640291100130931592476947039594534091712439725910824464041369437214882735569457960195706066910115550846036218564879049824637636933523124527673023509902384562593308458535947618938548217730724301514332534557897685665818135293881559131897785611512135309743061269150262133278037512670478197101087070934633612917410929197914096704561734190773462352545554916851426731961340237088971725635635543282089298260569745637425632461263601801891438740624411442662141557570938706394352379095371889685685103402868526538410311836070563401883167696796792738506314877687052775914155790503339542855014974445319855205885180830254900146991749000488946947366442930823631582323591876920949637111417691494413126380567371559131694611116649356721308702795562163501440966525396638452571686178336105497694603133453808972261952054457397966952173574816184442616092977288406221402091374925432687226088540527181052628301850654463941138393797536095209156627888155265411115187890630899327349753818950767462319724200015232333970604455018872696278730483079903048383909383933576158378735409043706816541527335477491853845075310555518929376748031438757549601388395514623105656567872489689731368134824713497645736812762898428778027999825362728855162617814360337169037681982086673934378977005338237187952069621213500819825677630165911597389298807910072268843600045766394590352730079235666672399132006337966546327043690873753719052048558608022145054619830209010523468451643770962797295941190717)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393924196131103234665348341002874274067079]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 136 s17 12800 (Replay.Compact.unpack 136 12800 513197109109275609986059622695436884049323683069708054320873582974599973717564610998676109688227188634462790727749211364986269403818111148869628368946883583213228996508628279239484812613748805513410211673343267205830809966375090427106343734320981557747741359726190606300117585642292292978344170165533244717534649458703181149466411151174831735844471639331026202625609677854340609206287088175602381065322123614119273558238441317551712058251211471640339530155895683986298666224317840516807197667339552487589183653089282486600267925858851643764724978957059337038449578422162217705346036914060457768033569479661732730140402388880231135474798054891329742488227249264900439969792326773584997672904865996780886044798251908311289151994021137568532269021)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064140031611562720230185091741320874948815392570605568 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12935
  rw [show get s18 12935 = 115792089237316195430743064140031611562720230185091741320874948815392570605568 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430743064140031611562720230185091741320874948815392570605568 : Nat).testBit i → i=28 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064140031611562720230185091741320874948815392570605568 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064140031611562720230185091741320874948815392570605568 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064140031611562720230185091741320874948815392570605568 : Nat).testBit i.val → i.val=28 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
