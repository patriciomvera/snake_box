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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 6346382602072256233604) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844950634499) (leaf 28039090167811))))) (.fork (.fork (.fork (leaf 45631276212227) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 46730922074131) (leaf 46731190509587))) (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46731190509573) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 47830836371475)))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 18143619768329) (leaf 48930482233367)) (.fork (leaf 31337759301641) (.fork (leaf 48929945346057) (leaf 48932092846103)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 48932092846101)) (.fork (leaf 48932092846089) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 88520954929289)) (.fork (leaf 119307817394327) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (.fork (leaf 50029725442067) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 120407194820755) (.fork (leaf 6862900449933387776138) (leaf 8043618172539944263818)))) (.fork (.fork (leaf 8043618171440365453450) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51129505521677)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33537050976269) (leaf 51129237020685)) (.fork (leaf 51131384569877) (leaf 51131384569869))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (leaf 34636831121435)) (.fork (leaf 34636831121431) (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)))) (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 105014166282395) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 88521357582479) (leaf 122606352326807)) (.fork (leaf 122608365609119) (leaf 105014032031887))) (.fork (.fork (leaf 122608365592731) (leaf 105014031999119)) (.fork (leaf 122606218043535) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))) (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 53328528793625) (.fork (leaf 18143888220177) (leaf 53328528777241)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773784) (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280))))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 55528357404707) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 125906229436579) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56627600613411))) (.fork (.fork (leaf 56628003282983) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 100616656707747))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005338427555)))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 31338833174565)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57728185999399) (leaf 57727112241161))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104984289447)))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104984289445) (.fork (leaf 128104447385737) (leaf 6789194545579406164104)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 129204361715875))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 26941055131661)))))) (.fork (.fork (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964941) (leaf 26941055082509))) (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 131404458762415))) (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (leaf 26941189365801) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 62125695688721) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))))) (.fork (.fork (.fork (leaf 8855301943827363070096) (leaf 63225878470707)) (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133602945179827)))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 103915996995749)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 9002839869819446395028)) (.fork (leaf 1499191) (.fork (leaf 105015777091751) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 135802102669479) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 94300641436780481776877608) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 1548349)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 68723570745373))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511))))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 96114251527134608588390430)))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311)))))) (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 114912724082885) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026216531) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))) (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51132995625029) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (.fork (leaf 117112149942421) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 138003676356811) (.fork (leaf 122610245001371) (leaf 120410684874907)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 53332555816989) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 123709890928845)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662))))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051153) (.fork (leaf 53332689952801) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555735073) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (leaf 123710025179297))) (.fork (.fork (leaf 123709890961617) (leaf 123709890961569)) (.fork (leaf 123709622460577) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 63229100089443) (leaf 106993846205060452603936802)))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930430971973) (leaf 59930430971941)) (.fork (leaf 59930162274341) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218)))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 68726792478765)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 132507057873125) (leaf 139104396091627))))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104127590605)))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 62129856929895)))))) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 132507191877809)))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 66528440164409)))))) (.fork (.fork (.fork (.fork (leaf 70926621024345) (leaf 70926621024313)) (.fork (leaf 70926620893241) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068411)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 139104127525053) (.fork (leaf 9445872513900345131228) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 70927023726687) (leaf 69826438225983)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926621089889) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3424517) (.fork (leaf 3449251) (leaf 3457285)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3227913) (.fork (leaf 3260681) (leaf 3293449))))) (.fork (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3408145)))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3358995) (leaf 3490067)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3375389) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3408159)))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3391779) (.fork (leaf 3424547) (leaf 3178789)))))) (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3326245)) (.fork (leaf 3162407) (leaf 3211559))) (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169))))) (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3522857) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3359023)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3178809))) (.fork (.fork (leaf 3211577) (leaf 3227961)) (.fork (leaf 3277113) (.fork (leaf 3326265) (leaf 3359035))))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3244351)) (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3178821)))))) (.fork (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3293509) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511))))) (.fork (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3244369)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342673) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3539285))) (.fork (.fork (leaf 3424599) (leaf 3490135)) (.fork (leaf 3359067) (.fork (leaf 3391835) (leaf 3490139))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3277149) (.fork (leaf 3162463) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993)))))) (.fork (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3228003))) (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301))))) (.fork (.fork (.fork (leaf 3359079) (leaf 3408231)) (.fork (leaf 3359083) (.fork (leaf 3391851) (leaf 3441003)))) (.fork (.fork (leaf 3457387) (leaf 3539307)) (.fork (leaf 3178861) (.fork (leaf 3211631) (leaf 3244399)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3424627))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 10201653272) (leaf 11275395112)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 12483354682) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 16912539772)) (.fork (leaf 17046757502) (.fork (leaf 11275427880) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12483387450)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 16912572540)))) (.fork (.fork (leaf 105562780467216) (leaf 123154966773776)) (.fork (leaf 131951059927056) (.fork (leaf 105563317338136) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 105563719991326) (leaf 105564391079976)) (.fork (leaf 13892911144) (leaf 125355600674856))) (.fork (.fork (leaf 105564793733166) (leaf 105565196386356)) (.fork (leaf 105565599039546) (.fork (leaf 139650460008506) (leaf 12885549120))))) (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 123159530176596) (leaf 136354743648356)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [10, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 3, 27] (by decide)),⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [3, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.upC 13 0 [5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 10, 30] (by decide)),⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 18, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [42, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 60] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 63] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 0 [63, 54, 46] (by decide)),(m.upC 62 0 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 1 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 1 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),⟨(m.bitC 3 3 (by decide)),(m.bitC 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 1 (by decide)),⟨(m.bitC 16 2 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 17 5 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 27 1 (by decide)),(m.bitC 27 2 (by decide))⟩,⟨(m.bitC 27 3 (by decide)),⟨(m.bitC 27 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 4 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 44 1 (by decide)),(m.bitC 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),⟨(m.bitC 52 1 (by decide)),(m.bitC 52 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,5100507138,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81366276542478,151735020720143,81367350284304,151736094461969,151738241945618,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379802542111,112156360675360,182525104853025,332092513292322,340888606314531,464033908625444,340889143185445,464034445496358,393666775060519,464035519238184,85771840229417,94567933251626,94568470122539,367281180872748,376077273894957,499222576205870,376077810765871,499223113076784,499224186818609,57720213555,62015180852,53959954485,62015639606,62013018167,178140481753145,195732667797562,230917039886395,160547220000828,195734815412285,230919187501118,178140479787071,230921334984768,230917037920321,459649822396482,477242008440899,512426380529732,442056560644165,477244156055622,512428528144455,512430675628104,477242006474825,512426378563658,398961164933269543421546572,58794086477,63089053774,55033827407,63089512528,63086891089,34536232497912903700563,178141555494996,204530908565589,204529834561622,169343313154135,239718501879896,459650896138329,521224621297754,459650894303323,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,32174977212080062009450,208931102888043,195736424386668,477245766996077,490440443531374,543217001664623,477245765030000,490439906529393,472846644777074,490439904563315,543216462696564,208932176760949,204533591281782,490441517404279,486042933760120,486042931925113,490440980271226,552014705430651,490440978436220,481642737930365,427975384820241810414702718,34536448719079703908479,244119770468480,230925091967105,244119231500418,512434434576515,525629111111812,543221297156229,512434432610438,525628574109831,508035312357512,543222907768969,525628572143754,239722258862219,244120305373324,525630184984717,521231601340558,521231599505551,525629647851664,552019000922257,525629646016658,516831405510803,31947657364,33021399189,31410196630,31409672343,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,66311590052,67385331877,65774129318,65773605031,65772556456,67385397417,66311000234,66310475947,66309427372,67384742061,67384217774,67383169199,60941766832,60940718257,56645750962,302267762492004626020765875,274910391472308,266113224183989,266113223659702,274909317206199,274909316681912,257312835670201,556419732115642,547622564827323,547622564303036,547622563254461,556418657849534,556418657325247,556418656276672,538822176313537,538822175264962,538817880297667,279308438048964,266113761120453,266113760596166,279307900653767,279307900129480,560817778692297,547623101763786,547623101239499,547623100190924,560817241297101,560817240772814,560817239724239,543220758712528,543216463745233,279309511921874,274910926442707,279308974526676,279308974002389,279308972953814,270508584964311,270504289997016,560818852565209,556420268658906,556420268134619,560818315170012,560818314645725,379611858025047785011482847,3723878398533908715133967536353,33649887875507965694179,2416744297419774144179768430820,295012731564574974149791974,27451673835331179581673,251482546378130106297258219,30506011840789485172599468301488364,311907879299243541086212334,23909610725211147210991,2416152817,4026765555,6174249204,10469216501,36780085495,38390698233,40538181883,44833149181,3490025727,4026896641,11543089411,37853958405,38390829319,41612054793,45907022091,129757137703180,129756063437069,129756062912782,402469848453391,398071264547088,398071264022801,402469311058194,402469310533907,391704363136410020340699412,391706724319651455163306261,31289353326164871090454,33650536567599693697303,394124871286943072905269528,33945864629959086248217,191337842970906,200133935993115,186939257491740,200134472864029,472847183614238,481643276636447,468448598135072,481643813507361,472846644646178,481642737668387,226526510551332,235322603573541,222127925072166,235323140444455,508035851194664,516831944216873,503637265715498,516832481087787,508035312226604,516831405248813,110874169647,2476177510334501902959153615152,2476177510334501902959958921521,37635807919851809476915,379619974628471217820340533,305892768649057683332469047,257527913381994995692802361,2079954478262363281442927644986,276870726549865660946780476,104431063357,111947911486,102821105983,110876397888,295010370093067964573847873,114094936386,3783414369405650210799482769731,461828554846805744978694469,461828554846755158853521735,473913975381508598435877192,2476177510334555939557612818761,494455678061052546466845003,2535607095586705494856107430220,24339961177120203982164849943744845,23041778044314926414897535674814799,2416735834053376898483818205520,2416750342639204063090515775825,295010370093067977458749778,2476152119350389026202514690387,2476177510334592010144664064340,116241895765,102822875478,301056917940763964056211803,2060145021258005580073207730524,5709682305685905030576451060872606052309700957,291385511383846930658562399,36750364204313750999393,295010370147117758516138339,278084965896596592349352293,31288614639056880046439,3268312835528038054057002471785,79734280557,102823137647,2416750342639168027681126224241,102286266738,113023684979,102284235124,2436495720376259463441191375221,297423793991242605182685558,309521760167592166357209463,28042366043830084112761,229723062631056051436032378,478750269027835068952154493,484784271504135513069195647,102285480321,3819501137640591747,309522350427382525748711812,295004909280271238586569096,308304126367774272855937417,2525627403204806843238224007562,162185370026511246986551563982979010955,113022505356,37783417958417406103950,309521760131528172886528399,2991152092830333721278320939409,3783299521305122794240196153746,470287788290532664729211284,105505984917,20771653705709708188292620749050264,470277161668759962972721561,67797605706495997883648211980384342429,4139789973480088190715560038814,309522645683378482124132767,84567036321,3119739471842978618173023195554,664302963572076130396118206641637491347875,102283776420,2416744297419774144189433156005,309522645683402684265075110,24015571433298488652639064568369575,24015492190628864552925920927945128,27009186215327559356841,105505788330,3723877189608053071708579172780,309521760077451992008266159,170161387157184808187556202357419348404,3763492480381354750471275680181,111948763574,301056475002715806500065720,309522645611327497235796411,10304702166201142054406405964435903,20771653702081897369456455469699527,25475914766627096899847914416869832,37783526058004213338570,111412810187,111950074316,2535592586410618522293267632589,309522645737421677652578766,2416724951802412891149093212623,2535602259293131203978389131728,284130628156466261864092113,3525797111177821447951515521490,4169529558678970041954773570004,114095002069,102820712919,116242289112,4288292003014744089700254093785,295012731672674566863458778,3723878399419406515654096589275,2357267556681259363553881133532,1881880445346907620353327534557,101211345375,309522645665377284733538784,34536232493505190302182,297430878405763610013012455,2535592586705838537842948084201,2535609513438380695726400180714,2436495720376259463441191571947,308303240906033336071000556,37634654943360616010222,1733320387077744297390018793967,114094805488,101209903601,2535609513438380711117683921394,309522645683349892941976051,309521760131528172617110005,295011697718145550341771766,302266581756288516842918391,309522645611314291016176120,36602664210315653419514,24339961175909654795021939850646012,23204007592449161808782309384983038,25475914766626949163754738206708223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 25087614742501572430838086620879457973595344632735116003225676544991400531728110678843210213719136645000352235830882180885737323708859304097521039370124157268471524422456657808211611162609964622417011181589266579306188707464270573770784223313440457507665750652894746289244200191745085161032532522985715237959833407339840674734804512412441264576339111285218104309810427114479216405816257350466153654915271750155769186011825255218290282018222350289878222116176335176132221323249783061230546476654759530699632388927992112273642107267422751313340028243120327008368518631073544597021652696932739631079872671801183329650579483405076272207063595861185331422191360638910291939863269003941888194583794508603715402792514129398885473238699213500591635180703279648944871530656452328203268386300819520664695158166712669186973068508807044588275523642933473806925529990228766498388906529781072660792321501181412082493557992016125087779859778696956854277967519518340616356941444313732199260209877529667092381460025956024619697281422936629445403537931984875704312262379051705841493761899996480346483219643323332474143389648404961199059778044666797509089799138125286672662314382188086620139875744630638891036037841192667549302208648594380340531635580359323685430972861214665907229962484869317010539885830263079711529978143659548790681080674586987757520644693884747172501771931371359119256505397181234238928133184340247202909647380051541942371144934358602173807574025994634105352775641798758617162882074570386048634344826645017007103962343970188716125866207717640612051695266633505319120990307180996916482397164824644942320278046681821552614581455182499809963493645104888451764166590574958810484535046730175512401099476485322640466587634683920333801760634805395960259610318030857188304260600851940171437357753229409236715026453209731720630162222325316370927569930769049656613086526600975145294399746051428858966187838172238366233593086039664083757851031458978607303508891626187640262462882197021257447577558276343980839943536039742912436024067632733968331398300945387126798659178434491388249558744283488326655467426507002711628615444960696724352187659069714548901810307250935366462793254508619557424586263044986066508581831604996809498521850832677637603310701851249014272027277081521340802311130864256235661913928201471929062755672683532128439623682997171935508875322407733992260380391613932761806907682780056631949737622986014314607881313848871863614876306363194736840601556705621793412828803457214578888952562160841684122763037944892529019305601773260034139617860299465874426650068644947097889221705081027599292238161193050422555923226452486977304444224520063200420277650496532043911433769826378037445552723264999255445312488456617199344277486707123177894001139769652633120043485880629148522256897084572832498397659443937830618584180383294001947116872241031473248351390162085707482066624913198378365734585653027461438184193778494559462370596743677253669198590688748571719541663603695082624647980940099945044370432653386219550333727156157178530967249757858415201358034153366492744019800653732398502685837577774545590369264122382019774205854235645593152315810583996385801820480689838616596606202273130414689321602087391225337023261005309892969268046641301817710785032638373103663283089371421774070006078695842309135756501023824034056966271746388644371726279065967597089314176716003724500801978828981876271086817637279050092804324138148778985181892087335979464472952138022029306159442380763380931978276672850255918048675488797738576149344939617986208798130672556917107919876344266098678803752367036489161292922937450078908173197462363756734938306442917576226935898038950069528835087084317045253529587518006469873573596034779596990664221993998184179193892880431061530726104132939608448418360558716178495514476808146433673218057351296318275923591802044766722630564154807404227763889590416657129082132546414916718770998837721342807684046038018044991457337103666967185108720486088508074417015720617077925261165166212002213075971358394072224059251705028043601272408702503570599624086948911842012084260734581276054122448902627041993047465870380643746727366444161745007230129147143435602395930973401756614967793728094308639603178734577344017594479804397334920329191974840101841357930200229432337172242575822124455362337226859769354374235542509352583032221953291082988227103138823530408636381143267879070035938557027853917426501357253470010242968595191221400126375727467650148864861035323595948034)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25475914766626949163754738743677440,101212262913,23041728504950476403144989771960835,29856974740725743986936139547644420,696982703330798953933988280747377105998345,3109780340941191454815375233546,99062551051,2981114373781908800883807228428,70456386216624323759461067773664432656,4090301387899555467252321817106,23041728506159402222755218484400659,309521760131547963826410004,111946928661,2535602259293131199580342620694,115170382359,2436495720376259463445487063576,3367340786149004507199608328731,30992789678531565930422283925426716,3783298311641415349487571767837,287752387290192786956325406,30992789678531565930457468298039840,116242420257,479948568225676996370371107,2060145021257879461690650006052,297423793991242607867564582,479958604479581744309408296,70457359891139638563532955323616924204,110873776685,115168023086,696982703006230821012279327862065770959407,24339961175909507221069350174233136,84567102003,73112570400034631188710815710216786485,308312981777792938081489462,73112570400034631188710822307286553143,461828407164757958756635196,24502240263406274219370601326875197,3733752895034952956850416652862,3783299521304960605267365433921,114097164866,4209150892753042071183292895811,115168154181,3119720129029576518541408604743,37635771961429442105929,2436488466673677722497690833489,2535602259293131190784249074258,3723877189608053071699988222547,27585315141253940271372237661835861,101209379414,3723878398533908723922275439193,3723878398533908688737902826075,116242879068,25475914766626949163759140548285021,3733780710070000138483015848542,22717170333583424735482398665904737,3763492480676610742045980365410,297422908529501671078990435,84566512229,102283252326,2436495720376259463445486867047,3119739471842978618173022409320,25475914764209097614608468057952874,23041728506161468258095874416710251,3367345621852282965716307153517,2931643918988356115240303333998,2436488466673677724694029636207,3109780340941191465814249509490,3763492480381300654490599133811,30506011840789780536712618435154548,111947453045,113021063798,36749337333016075899513,67798417171261757632956485501488140926,257527470516024240295744127,2476177510334501825987165655680,114094019201,113020539522,28558900526089675536221329599468163,241814238730091270764696196,109799772805,251480184924657298249781894,2268127411667032521142139196040,461828554846790343225610889,30506011840789780320504639868670602,2416716485041508486718147039883,249922448552422044946299815446302036623,1822468994867658184605565194896,4169536812676645655884194386578,29856974723799011120428926998319764,24583548243775866126092999677252251,24015571418791378817272311907095197,24015403004543193405155310282773150,3109852876785534289526578057888,251480184924657299323392673,2773151323824055724554484060835,116241765028,29856974740725743914863152077509285,30506011840787714231125196656087718,3723985992931854458917058515623,23041728506159402222755220095013544,105504740009,67797605706496000835523644320311874221,163514598081719703039442622885966910128,305893801864919384413311666,34831632655246777520820,1328621887211119427156409920999575716369080,111949288121,156867484428278604078075700368811659965,3733767407458171298338078069445,297428516934256594264888007,658865096222756314780510634852445407810256,84416120145519756447639098199015985874,489630011036498777707057881,32470161148251430589147,2228553225847625515833628431069,232141207274246138462376670,454574999821002989960434401,29856974723800339718409370964759266,379620269776376397172642531,25475786020863011220288324153807588,116241961701,696978714916565614411619260651752140182255,114096771824,3733767409819642805337719968498,84416120135592052156078966266611766003,2436495720376259463439580762868,297423793991242611088888565,28337117550869238256375,302267467254038449236808441,295011108088938300936131322,29856974733472189105270564448539387,1065678039078857287007594720008810947028783441850045181,85080409535713575534448343484636205822,20284846164662158320711406885868289,696982702356688631741398027796764844823298,2270441056083287990353557031297974744519434,3654553752791684163433583874829,23041728536384761322409794609124110,32321614270791040504592,3783299521305050712447506158353,232139437269527187454071571,259946208121448170961605397,2436488466673677744489534001942,37191554706249824998168,34240472037204135482138,102822351644,3793203037191682791817545257757,3773395996563116707419159270174,17607211490448207439172836396733215,32026394321216353145633,470287197922664710911759139,276872350151616307126080295,295012731564574974148907817,12667307891352947544290165751125940642894975787,22717170333583424789525594193957676,10304702164986902995967419068748590,680637185043761743939122031412482794525487,30506011840789780536690616122512176,304684728561435151883965233,33060384698677232177971,3773396000105323967916474635060,2416724951802412891149093475127,11330139853836081800205657275473748811833152315,232141208409159846461412156,2466254643221995685269370573630,2515763782460643948986347033408,2515764992124333326563903804225,2515764992124405384157941732162,2515784337298990773607721866051,2377097571032919215550838608708,2515783127635229254868411618117,2377133843235266664079709705030,301058983453634264909747015,308312538371322039957984072,278084522940520851268703049,2218658173032152683010557219658,2387030109256474025168583267147,2466258271770738362762127217484,2515764992124405432545580159821,2278072040624667082946726859598,170161387157173929478240947597052220239,170161387127454901184551946952273564496,2387030107042468368978693591891,391706724409732243803738964,2466254643222374073399976661846,31073919300019439943846206041920343,3644650234838908650420291539801,188758245818256041771140290495912907611,32174472690159777059676,30108185147923100734301,32174472685761461818206,27451601799733551108959,33945143970446965805920,34535655966783267246945,34535655962384952005474,29517817271173190390627,31583672463447323906916,29517529023204852634469,29517817253581004346214,25385530408289024742247,2505894111331043939924721013608,285340291935891636538872682,406215605132538870822867819,442485446296811935570006892,442483380261475680100225901,336094070185619924984599406,336094070185633119124132719,319167042135229309839872880,319167042423477278177629041,319167042423459685991584626,355439244482743809409618803,355439244482730615270085492,423142632912737698656752501,423138205676134613663028086,406215605402765844656952183,406213243949297436000260984,297422908529495076428682105,308303240906033340366492538,279289906697023172663087995,19554540751508868847492566442054535,297423793973223807016080265,3723878398533908730530352501642,2476177509596668168808595821451,30911660032861337989466484223644556,35049271596843900279592537636475789,454574852247050402700891023,493256788495342665231176592,493257378863210619048629137,4120007120223468589941995541394,4159626037183951283645597422483,4278468280955347790035913347988,4090253029095270880087980479382,4090301392622498481251604566936,4090296559280619463344416560026,4090301394983969988251246465948,4209078345839049337029869605790,4209143638755366494641562391456,115167761313,115168220066,4248709354123799555275068380068,4248735956100614165207198208934,4248752881947676631531862561704,4248757717651027156438692467626,4129886453165805148516367045548,4129915473879630650048376542126,4129915476241102157048018441136,113023030193,4169464264581917168233097630643,4169500534422937317313139020724,4169524719433412293938318611382,104430277559,104432899000,105506575289,475112864947218479671546811,475123491568991181428036541,106577564606,106578023359,106578547648,106579137473,106579530690,479959195063670864927069124,107651306437,484794307758040261008233415,484794898125908214825685961,108725048266,489619974782594029768020940,109798986701,109799707598,109800362959,282920816586847326348252112,282920816586847324200768465,282920816586847320442672082,282920816586847328495735763,282920816586847322590155732,282920816586847323127026645,282920816586847330643219414,2317687329479453352420422849496,34536232493511633540057,30255578934535570723802,34682797512225863111643,4863988760683451358,4863953572553266145,4863988756925354980,28337333750042583897063,28337045488880106607594,28337333719256258319341,309522645737428285192541167,37783417951811477476337,32470161148247404024819,2505885652097600298778958631924,2416677798529620899475105158134,295012731564541987458782199,19797969280834683930549271726265336,3842686782198348028180892357625,897986070980790432665326748704344868022670013302510589,155535254120819163828869227908949283839]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 144024144569204796714363149358818599895855394522502793391474805558320102841830790340860303887076334333000305810139923336262686525707922403349281264224164262491315460099404068490024106323652430841818559203508094282512306339488451319597711311184730940622351347747946868154648916275092848715358636038799510958962799516171096139000380729139165596502293633803432819453269253094129186617291064356761233391168326621750054203290652066549918641170742021302067361061866343942612193906920176693433071661770399544726083392530461643867417398764745251211405548620443311087862000042796631480235407181670525555492284773526971471241775460671870807509550397013237956125409343590363082315869019723562627410686691906895270024659807787680573765537992404129580268090607818845816763522722070460306173317382526592009151613228132939178354513835374627737401489814063743075099415321159446745161756343007960810322522905696476275620923298156092448411526438070586388507587841866302813123183288145073888617430101846409857248343406438896936697715341824493415833384915565648675637324747838047712290913364639307781709207902916143460461668924118523540471577933827482891038363229997600769493615247054154662966778929899043905028208981319838741186657999921265872422548303824977253133282555169857724012101459819868750057145411941578405338570117323737034913899677511512937028121495013247371046487822362580269851722439466785257819743029023861840185726960459640789984727281997382349367698007860716234350182033165815364756778920031074481846252981679329040859741455167749226783102108495939855848485734681022248368718522670748874398003166501088842691680185456209509408527918200856503437420099736769190487213717611452031507516407113389655298781237189283005983069682338487440122491773745289198312415612840172541567384173718567341386092353303453010136443687468273580095368275454736802922510953376102584099649022275042703010676839971086470429726674192509904732405222988746341285447003416960220792173382445270649628890042664831899017267347685236805883685505388625081047239869751329654567504492052435462223267004110416171145870519909293653116681077056208440010284397905443149383579192097153969767495657292335708799961646029007622817330079664740532132172981977064808339333965573014714766344904048237579376233619649824538977543819426080395755628819206086596597639699603065215705418380552721574593406461643273789944686666329622139579415550920234189351349791789760955816932277389817732842962264812721773221873323379287660452427321658291598150251795536133853413121735573591243666014678496100618562629109579482322837463092025289692825995596752621651414973744828725386475855210323782935036303132092758583316956858896793080992896765466873317184490559147416870780448138812747536497772043728721145108188541479616417026785374696602071087714295182051709805757035512170462367417810417421601026436380289595803558532899003622374043799900392195027737327406878728041263610951579085509378736976873392078624098260487106126953371951821974414534203060357120200984063971460857297110044914891531039688112595391129243443554356767707640463607460087009719932256780830611094698618404514668379318338104937916024563772647012238908388424529931271348205029649966156951682314342736438128503738633276092705346235703541808644577933570653314513629642485149680686217464054652988468089046013953429731528500728244942563740807288019693428486592293874013123423876596494081700095955235805390984925383875893228352940849236569704118349968267918641557043894963791189885798158463848580810921484372571534907078488938016373513621792948032718142400016052854091442511453902579038674071371377368136669932418596199842016734695519902551103163406377838442028947803911733843243835519161033330656053475237397433249184222339596534740041722696616883464787528283342423451389647267225610776560731214358827451559202947321656345951442994518537397539740848578193548709372706282413275990426281458064356838233165563767883257393683020901491669451930020592151671075893288627468503766987243571547021243313105223100613725575330704266399786729210512)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1901686277344567759719668061185,20528027078161834563482740957778950,305893801810869576514278410,291385954105665107338073099,278084522940520860127073293,295012731618624756815860750,308303093296032159240262674,302264663006639271734514709,305891440393412376986752022,9991942659529028068114634182123417767868634136,30506962616218127946426125511300122,2436534410725430145565474788379,3819512132756706333,2416735833167861145145346495518,6253324199153043715372595002687918445378619028803667629093,2416739461273719756116578145318,162184964378319168934655794120283395114,18662045397050226498220725339427883,34240472021809630516269,308312981777792936201655342,30831778316589461103425851427263537,3486308759976618438091416278066,2387034944959824541282809680948,167502525477800362327216208234809529399,232141208373131048906036280,295011698492852656843920442,302267467019820483630142524,302267467019816075650634814,32174472685761461916735,696973397598874853089400212353379520746560,664272391165903886098524722651838063973442,279812878904908069674180437794372588614,2416739461273719753907621893195,27156778182317086839885,1881891329073773311748234581071,222467293797830244033664081,2129510768264001333967905723474,19797899951356633096873553030190164,308313128739189992433128534,2476177510334501916162689406039,2436525944407211570107343934552,2416739461273719729718365951065,295012731564508993519981658,2436488466673677744489534297181,34978377824552296485982,2466254644403037751711425893472,85080896313483610685307660606423372897,411048357058066173695497315,111000923499641242429787873378697647204,166173297343346817027320409715485774949,160190797717480926928280161294508758121,10081102089498557185378438078499934931316118635,218840368692951995351569517,3486308759976618446889656783982,297428516934256593191146608,101211870321,75729799970727545523862041316817633639645209935001110085571716,2047364697973484414159784232609026472023174,3723869935315049452601081599111,2218658173032206726206085665930,3723878398533656513547049145483,24015571418791378763220315990955149,24339961177118137820708011818652815,71783180135054858235495241966531974291,2416745504574418062178744145044,2416730997464582686614689027221,3763492480381300674281539540120,279289906678997778231399579,2218658173474874540779586458780,392916535835196397548016797,1901697160333869913147228951715,297423793973217209137468581,3921925832277013384419533460647,36306615475246240863401,286549955535177423356171435,27585225980556892053241344731944108,10304672454428764718536550725424301,299847992103104139846980782,27451601799733551273135,122302606976214152304122268360259015857,305890702469599640033039538,2060175245436513613930310276275,5665048142198713684233763371006647496075973824,3109858921414632362678089487556,2268127411667122595333709862085,365107256982870868519883975,357857391305911442713318601,10223433859156517706547049635321035,2287986436843855914930518725836,309522645611320897482626255,3733781917667456045622029194448,2307797108824925572868450817234,4107742508908418259,2436553755900015493231129433300,295011108088942715088803030,2218658173031756291474678879448,309522645467177120492655834,37045314008291889779932,28337495925805704811742,291386101679666081696847072,2297896001934901052658784933089,295012731672674566862410978,29856974723800044570495395249558755,32911838036754411623652,2416724951802412882353000191205,2387020430027524740010343666918,2337507670653596706381431477480,295010370201160965587342569,276877220776704463463421164,1328615238961551985241418645183443440243949,259945322155253498645157102,164178806342241250217923298087833441520,164844069486232948137899918192171685106,20122596786517113258000764537804021,36455018197933184128248,1285060426603059688528929517060357298853114,298634195694498312483771644,34831632655242214118654,1252380688629317647415782936513765103899906,1339506269842911637459223167849955852293382,297428959638095568348845321,2357267556533577324573147829514,29518339723916216669451,2535592586705766480249178592524,295010370201167567220512013,34978918342278345528591,19797899952564673418709661704131857,309522645467170511610942738,232141947287938018852672787,309522645683378491520423188,3109856503562993133419739550997,193451598171349688572155158,27156489905753658496281,31879811277092125316379,309522645683378489909810461,295009779833293012843762974,16771554335426099250938228079761711996151272735,33101942368427631102561061720888608,309518217960358055976408353,22067737067318784428360186361943330,259947093583189105867265316,2476177510334664067738701993253,276876482852898333780481318,3836152894397205858900489783390719197829010727,309518217906306064357266729,1393965405119936693077053932990426079302956,29856974740725743986936139279144237,19311171596153290128352630305920305,380830377250577804051322163,10348711026563363692348696702363771761456059702,2287990063768852693607158781240,4209143638755366494642367698233,34481304692310739782954165007095098,30506001937269466199600823354561851,29856964820279730287453196325000509,24339961175909212001093382643946814,28883300220580402643788181124977983,2535573241236033231802486789440,20284846164662158320711406885377345,229723062631075845329589570,36602375944750834128199,34093618750726335108425,2436487257009826217531498337611,170161387157184804940532860442506171726,461828407020607583086941519,31289353326164872172880,2218658173032098639815028774225,3423140386208716115,73112408130840983329384587631895942485,309521759915285021760066903,32617194547928806298968,305892768649057679571948890,305892768721132865795921244,3763488853161210035830299432286,257529537037775644066321760,1344948793871870880754363599090285138679141,85080571794990405781694210867874370922,10304672454430092956116870290117995,10323273131373531958878941419881065943535282471914682127730,2278081712621519810338830161267,73112570400034631188710815706995168629,2466267943767591090154230519159,261155133526676654541411705,222466703393909317098968443,23203690676168195185877944975693181,493260478438632557954405759,4129890079943263992403891164544,34241282748907394602370,696982703330798934589699265315005591983491,32617663014660034663812,2535592586410672580881959851397,67798741600669224645452894423341995399,24339485793635942417321298967958920,24339485792427016597706669793252745,309521760167585557207356810,30506011840789780536712614946051467,2377133843235320707275238151564,2386991415807583766335438624142,2297859734160186512994514539919,11017880384501792232010984428409644335335740817,577178715886279451109385750502753301632403,83086161844304760256977487909752542616,696981374102832885625458337764288428250521,95841326490,631635859755516942799583184777927449515420,2387036148129485328603557598621,2515764992124333326563098498462,7367990149743351199,309522350427382521722148256,19554610085816718812493737581876641,1901671769201714720458137408931,308303093296051953671116196,2535609513438380704522493203877,93547390278526606350949784779213706139477546636713,2416735833167915194939288622506,20528215254729396253992505972135339,2505877188731221047679568057773,2535609513438380717724418381230,309521760131583148199024049,1355848464654430051048671358871071753246131,1393954107331098769964994128340561229256121,2535609512847994848568916415930,166173459780887011455056630539221046716,411063852395152285389952445,9991866436278837767995297776654282891297035711,36306507388855183971777,116986019511631773278714811225905173955,23041778062448813709110373809427908,232139585672315835429426629,23041728506159402168703226862933447,2436557382677474330519436203464,1938474340153056681988588876679491552417226,1546370692859918862853756888927043240728011,3819512132757788108,479958309151519384916858317,2535592584787124941598610724303,2535592584787088910602568504784,155537363828188415961799053077890733522,579285906007988436431581652728403278976458865303760303301979674076,23041728536384761556596974963693021,38003146370543905904038880609934930414944398120418,302264220284781517201020387,391706724553847431879595492,18662085000253069805386085647259109,261155133526676650779710950,2535573241236087292592080786920,305893211515041631793321450,170161387157165462127401047161573479919,34979170576848733148656,470287197346133581006706161,1393946130908349612467946705881550094341618,2228552017807249618943145874931,307102579966384845933778422,2436525943521749829172438275575,302267762492004611255801336,5040545601560716992998840440027482803316921849,615300976753017211059428764651775691265530,2079970197102013431823213237756,2515783127635283298063940064765,2228552016921805903403476588031]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 159656793243377627538608408621607371759613420261335137923895433085753420374864392625700855613988218836416420132941186355343663071831447129699680393089481404051016290257539323774447492653737704660230677186343428063903464605791651094603606347133116144152816596625391956471592313959390988284348352761909222218542048943585633887740388578971588053804369360269085509481730670868808427340922221254821456299681736554827905583241032111301087604331917344442377191617139011304074894480809947698285343637743521822196501738194247295888483679763918849328350303593524322265174128799985651431998586728191105394748190549702691138071261302658614307633374447390612611174301827525376821233547963644425262257341091097897701772012515148404866941989103560814598426996476363614197416653032686380406170875249744808910898862322297093911497225801733262428580699394297699334120737865756895468015234853246321149010700132079581727261743294381327469683961138486283012105694245584414237568238741746242187267874352505904839535412901176104556197294631430503993851223419683184868510506746769079391785468135376033035799997949660692033825148361124497963370561853447168909616632303148311279951573707820796074320266796877941600014541141548417397200168834512479436001813388187421557413330197133291177927972957244765393350300101110169106756959229707614724505190170331308276505271460512324114813731240914495661223197386178332348439443552087299868673958298879986508728578083133666025913796405885889873439319071219118538179708110898328345361017329450666512337835865280100099100040344192732207262370767670531264948721397616570108730969714560002271907413914169323057881721511496705004451606653687623022166688332518705246372165007263946203910671360026310726688217631892181244442231965256870176754660017349877490989825791384262728536160464245387230148753354936113585050947962457980381241577844076378896307296946448400532897491355650416304698429445612470873972871643530359530328802374595906138867236631787490741736134186858282165408563493158392927450386732188065914895582252012307689677866129896967523504708229287777130398839844338820399570421768059599478057056090827447870460395391671192529451140696129792163712684193269438957308932022432498307406474626243438415527007557154155824833955988900397221323794453573384604641919573454356035082806712431369866585384722011232116326286216064261948756098570119998763622389416320000568876187827878293191362076735119684206362236548607356417618231146960362695060499060070625873013400757901891145315141336172272525666728761136950331403398275548622178827935009082782318280177274475354493727509561072766679600552670123960400887438918715348014287545012028787593636398057497381342220846390450466935857983847508738153090686034426912397185184639130866029494191700506986356807783992624954405773502878023355767987669687815945610818702053470902873940421774277518482795220318031673344861919452736910510379137179967046501243427014353549597785825552435655031705374219935821566563474957763589691857208941872597151560402900981253107691821119593620141464988243061998636702434718311588955904375210668666275156497662564318622829172079749575585206563924739105391520889609990006686231937495754820370064969198689929687993180942166431865849197631332255815430000889585390147340263152050827042194819339267153763161426476591378236569283185627564598571263253060836416612284446875090973420557383689507288938687401513373109953653000091642279682714057127170335041651904191571982321507033572804536930915901770883876788612408513819547355031058050978834777163911403118012845928582560452510769969730615918767474956542921961438727228314450529169313803033595077312783566919817817894530830947797896910257344043036495680186232448098421586473185168191981987135840022312640752173471387817301281285490007216704781802572470424534712952964150267223549392568815669034907429217919409850733463423512297542455397994348)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1272149491666300458289085926913464087531104615779210756,170161387176995477069626962895728023048,295010370201167567222085131,74445774203715786664649797383481398799,257528356446190115056555540,696982703574227492932243028544802441139733,272040779520321841877620247,3723878398533872664338930374169,34805427028982903952681496392341018,37783490022612004640285,3367337155682124784364033807905,2505882025615091126907235735075,24015373314535170207209913720804901,1990845768713719373350840833574,17931749874120247487606912100472361,93547390327539895908279510296628480561075934336554,2971226561680780267947893593643,34978125583382422361645,34387757689040325973550,4169522301286625155102569797167,1328614575402279006254626475759527662720560,1393964742534457092195852934133989343499827,3723878398533602450560311924277,281709381649664939238495799,2535602259293131190783443768888,3644650234838800546445638768189,319171912363912737499256382,2268149173217337386396398687808,243021246520722781740602946,4090301392622498481252409873989,83086161844304760256959469112122807880,3208861485036234814373688153674,76513318480,23123185018779166221138430469641816,22717170371062338806867943756502620,196735561181581219042491285537764316766,3723878398533818590357076350560,162184396411408589521477366148541584996,297422760865415492850128485,3109852876490368332564515100262,20284826335851861729320266833139303,37634654943364911502952,2515784337298918632445163083371,25475914764209097524518883861436024,307095494705136548119058041,3882326258719940343936451810939,35422018535405181605507,11419359164859204847098644526795036715389032078,30698553024673011177104,2297888753102746234897924626065,304685908918776304995669652,307104350277216629134726806,307104351286161486278301335,3549205980934084250,232140766624200333775738523,3927605124642084508,281713661888850952840025758,29518339688731844581023,37783417958408547636896,37783526058003408852641,1901671767873459075158502282914,47815762257045511870115,19960278086147424687383575307228836,459410703171512495842432677,276876482798848542256010918,295004614078322860752017063,20041358196074371364461795717682856,297430878387744801109087913,276871021877967608932832938,291385954105702490733385389,2535609513881102575493447620270,309522645521233511772427951,259946208121428378947196594,513811036672437910421018291,279289021235282238562309812,20771653702080126229825986624493241,454574999820965605759784634,305891440501511969968035515,3109852876490368361153159927484,2931588307957733810748174931645,2416735833905839001066553906878,2268179400643084937144448980671,2446459694656197445091262076608,3525793483957514632296224036546,3723877189607999037300553324227,3367348035571725408464978876100,3783298311641415384663353431749,3723878398533908750318340183751,159522938197328568146975895280666285768,4090256657200985369275139725002,4090256657200985375872209491661,10304702164988674459868046803375822,23041778053986333224013949181925071,1263270388984785606976159265425265105311440,85080896363065285472934564519535351505,85080409535713575534448336886492698322,236630168396478300087043061359214991059,70456386216586847059251190246918002388,249922448552422045979533735536020297429,763345238440767760225959042261213205674707571473127126,4639055953435535388672993800360205927404050135,109617440305272269612466644128948348147298585482968,305890702577699229794440927,211586961295173613380835040,2773168248785530329362929555169,2060175245436675725923904263906,2505877188731221047675273090791,10884048715314325628384766451984207245547149032,29856974723800044516414816594990825,2228535090779325331316591236843,2228535088418015971499210839789,101210035950,2228535088417871849713528215279,2931643927991231931933084915457,281713808976377404467910404,2416730997464690779602815686405,17038640560222510199717403774598069585535932167,2139382856949714265776266057481,10036380810403013601786179141290122486045480715,430393531643407235837728525,19797890041790804217986280237176592,14929596692195906993152298375091985,4090296559280673508740310439698,5709649635919088655512741982900857830319363860,1822466577016127052733388953374,144236816255699510408233278015553935137,309522645611314299606603554,3783299521305050719057461843748,37340209683300512241446,2535609513438380704520614156071,285340734711847580704872232,23041778062448813961316353404704553,2030464684493664487332731295531,309522645611292308568741676,2436525943521749829174854391597,2387025266911683102404143879982,276871169560024181851690799,24339485790008722218605243905120048,24502408684908899866776931010025266,2535592586705766480247299544884,1377629194755561517697662125271882166966071,309522645737445878182713148,165508034357877941549763662685065451325,160191284663678515975019082395018630975,163513705120849009428325977458597369664,290175847027835426066929475,163512407106055497606972960848680130372,24502408684908899884795727566804805,1230603282409491843918266367004386586007366,308312981777786339131889479,291385954105731089848112970,2832519253416520878227651761998,309522645665377289028507471,170161387176995472346557823917351769938,19960089892662723320120210279307093,2535592584787088904016773519190,297422760703314519340652376,85080896363070128997650544478802843481,1053714924651991962367140609291533174364189976364357468,279289021235262444668557150,299847992103141523242325855,1393966071762472687780312526587237726492519,380830377106427428381628264,309522645521213707139389289,4248721444857789279455200810858,3723878398533368230394339825515,309522350535468914121021293,3763488853161210035821708482414,20771653702077026978595050094598000,276871169560024183193868146,22067737067318341706502417332705139,162184639830051325739460424228714714996,165507790830268679532511307703632533368,2981032154871261537313967445882,28558900526089675518206931089725308,7133802972878182269,7061745375082157950,95841195903,8563954436618376301135137823358614712854124417,31073909396492041102154636983474050,28558900518836120726630940724336516,461828554846766162560096134,19797969280835569518415182232164231,284129004662733820374685578,29856974723799454220641849069541260,3723878398533872686337485445006,3644650234838854613822638233488,309522645737417289002293137,11419370059878419647168037100044983215687997330,24015403058946036005546125238114196,3525789855851890215112350799767,8564063334952213800136677870360157295491618714,34683914569881133914011,1812555803146926324958976579484,3783299521305122741461758973854,170161711725236725224758208268697868192,1339494970269310793653317756845070382798756,605584246746155173723923065945734052298986481368758649852575029159,295010370147117773816502185,473917517606792294112368554,19797969280835569518417393872934827,4209143639198070324807473797036,309518217924302840345171886,19797969284462789789188843414656943,3723878398533530359980925163440,3109849250008075445639591139249,2080014525801965701904715870424972638721972,30505942506474107692912768907483061,1339503611224640976504080513083081382500279,3783299521305104727055732283321,19960050273745172577713120886331322,1393965406418209002295562893294806182664123,22717170368644487329777069427562428,2436495720228649482054496196541,1045415228786829455761797949068030960080830,3892315606715947087957032310719,3852701525458814919160260335552,3971543769230211425550576261057,4011157850487343594347348236226,4040868417629307667988055332803,3922026173857911161597739407300,3971543775429326372593704376261,3852701531657929866203388450758,3892315612915062035000160425927,4050771931744475763144120211400,3931929687973079256753804285897,32129238419872409224308235301197770,1260188561508044655911585185355918483312165798616963020,1045417887567339584087673761923824240170957,1053660842088895054864968653201357962073222691227375566,1045417888541014099398050326985730058033103,8337350466872558716764393869352979835125390728085119309776,1045415228705749342203498732358870035994577,8564166793420803048093654938728425091928102866,8729669328988292655387088162016963122824259387315957405651,149088332559911633486132620839815774515560327026644,144702668009161952727261784434052576851353213507541,295009779797226828402890711,8564177683784798918624673400602329491743905753,4169488446050004713982757443546,305891440339298803585423323,3723877189607782855722345994204,24015492194255641885658020816918493,290170533230531735378204638,3525799527258447132141183703007,3367337155829698736953710188513,8564041554221706822344680990775962739557996515,18093989320935847619412965905242084,30505942512520507732433790361704421,8564041564191484886412073676820866642938566630,5082265909347024365172429729487232281520630113186123781334235967854578,5709682301696517112872505862614483629014390772,11330090846528293830519147172176117447820056565,3723878398533908750322634594294,3218876225344700218411908732919,229719372543494804548065274,8564177685115730676440048972730814321442101244,2466273990020326920764349257725,664292329748109851069134687919590429300734,2297859734160186512994514802687]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7748548010126869178042648922978473240368294541186843866894866622720675934154169492320976019980380507871334350511731674645735787255594364047478165138562110941572697433357459877481036222248236420981044775121830280789750574716950637689383379891252130586836459693859624082915567378740168290623187681356319318987984555543563681655197478546523448650053564222544629865581154452154166127556062854964200690089948583345365986912993216248772672694531308657195961643215593377396586568341925390728813510289599352889091538245162278738943124970476349183234242807810179866838675235609351774198587554003114844181812449753218838009615455515553943061011410837761436086508961801550942836480598600691170168359068400177332337919495891096010547631255707854962417783738151114087755765249281769991044188994116151223196977476727765150907810077767967720627761065361067877511969674195690098583185277592875013502185598236115543977042149864679076575868737146699595685054946412440810226170211107167394943043109916808101902873646107662843616475522275002238561713996458762787621118071303376532118024107550580108095294849152460299437346107676385564820819587252265191559931531079491147516404028059158079760784403602047285811445827770169121093097141533116795339213213040508211635984645228740292677786275703970324902683376845714925133891950415207389545929590590734184722084608619818211473154215471603851013265835752899679889058967161564540246376800527830784376480855758663831332622267018220976098364524737830152946842873882627637741406193756926262678561616307468967537639259338138662064818905423557244603659295964479967859841231122734424095636571705195068251265952954447785193455401520344435243644675972957877436684736827565311592778343440438301584553005887857436532599499981362726110881513469948459429684672757771353934884389420281916966924595141384615879219335766702230916087721985745789029763927899230255716128698927216154008441914020479663991680963263756204612097836317034381388800513196234544116838423399325690570063854774023427353548611376362771204350153395333726668649051272232078574575023923933876196089329915087969529529422703360065254745618040205404001576225356339344822543574247541406392912377398109621593582053597815423730143690481639829902527597979970493531748730660431535407894651802820458190016231811624644833776491742207124933247249712924050574234903087414968744247022406128883889003064513424710283225201614188290274456662897979373335123392632931642082179307401222360176692749050099691259115291869502607281325399389143497685848206705756122010569415081279146778889326203504447587215456449949440421866865917426584684597443973414113811744293071797540505440447060532320626301827273763118144545767324395515717374304122955577952210544686924112714595287281523385663821149186530830681771560843083200090276762950865607245369530314641179241359908356379786369677634055172287510564920756960768251705639461477061079128550145768949517342655150039570105152772611124154733959516503237712531177439126522098717555961209976727911459010094908453847960539014522515419786675516290121163428083970724969799577649220235308133356821287765845409559832061516389201125098828119996814355601405906056022608889373111662560967136524096607018897453910919335234209850392739859114308671950163974151821794102272144443591848870091650751742588395572471251759171775317342072372835431552922054889957365043913356833575281409205835283209597329860160125071808658502492190264257473296642606882058292387165048113703726903158245503077175450943400403524421372510097334679793658702290551109203702565310540399578783284996121124073457332779939485911019824380202685766810320038650580514700724639821974812792870180254589585712864743767388968511341529603185816753564768637584132500324339388357864384682551100457756409480327394661554103306814494820792629532474334048609127352241375427410465401664610986899101342105743548094633287809366733212281635509908052234212232746337462086252182451781603245668005344921558046502691908835574026831940230)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2386991416988733892787251746816,411052931922660649335396353,664292329748109851069134687923989281118210,20771693327045110696104533168232452,1822468994720084232015351912454,4040782583748739252703300098056,28558900518836120564490359022721034,20771693319791555742423152992589835,162184315222353895374032518914072778765,3549170796561995791,37340263726481544943633,309522645737393088470423570,2535607091896906265157354625043,302264220284781517737891862,22717170333582096497840501618284567,513810151120622790387406887,27156904261108635736105,365111831775401148487538731,309522350427382523064326193,2218658173474928583975114905650,1285058431381535315335934931806830628706355,309522645611279106643564596,302264663042668083249223733,3763492480381300654490329716790,28558900518838481963915570269689912,31436566948994058131522,290176585582277488735950917,579274657343784501690655370805927760746330578144090486994442524745,4960946149344821951198343831640851385959633457227615577244056458303565,17282514680680630446739420717520976,37635645818847963879508,22717170333583424789534391629158485,3931929687973529689284308768856,70156806774588338339935114089245567110346468104281,18662045389798737994244142227527770,299841940490078471507974242,4169533181028651826599611373667,3525783811222792086977740183652,1339498958034477301999706242413053505902693,24014927625895668190501392358086758,3525793483219698919139366246505,2307781390870665064049204205678,297422908529473087269967983,31436548934595548846193,89893100700505956235102878732905139253092898838645,259945322245334287285590134,30992789678531565876379096182626423,1252388663997292364165018034930467882408057,279288873571240062810691708,2436498138079459798265374578815,2228535091960331296396007839872,2436525943521749829172438472834,33945143970446965905539,309521760167611957566511236,170161387127454901184569965761446025351,2436498138227898598116036319369,272039745962226158515558544,8564145012689565923378682229689880355033716883,257528356446190115055900821,257528208872217734170646678,297423793973223808626890906,297422760919513692418054300,22798696191399046164036562293758113,10304702164988673883365509836871842,37783526016212301486244,2535602251323164881062425794729,2535592584787088897419703752874,84045845309455214612350730894724515730070372882605,295009337021345646195939506,459410260377588336681719988,70157743585565072092316395629452538859636633245877,18256347675284002096995674394073271,309522645521220304209156280,31436512846421143689401,35126762546024131369147,31731696813386354170044,37340155633507915405501,309522645737428272843036862,33208012896797813872831,34831578539479455078592,272037974948632716422617281,272037974534283957713115330,499298908349729660140624067,259946208121448173377919172,461828407164722774384023749,221258367852090647583955142,259946060457416992473520327,295004613916182279050860744,285340291827831633759869129,20203617472906831516939932925958346,154207811155368126830118547035684608203,2931588309728621241824291494093,2535607094258377719380438390990,3723869934872273547237672097999,3644649025912980940604503005392,152878502029946001881809438293377423569,1881891329073755308344841181394,10385792179652536075982462998845651,1045404594313766638322160378827955897506004,8276074915343750101992632363325653,1045415228786829446086997191256831389112534,22798626846204369433636498041346263,18199259345691526726125044881401754537798801624,253908023169185266345754480522927446233,143574068497001461475301993630702508250,165508034338052763786771965735784683739,696978715322154376892464543856469834504412,128627310138182612593645093906624390137673543358686,620393787762087935201043542103521454606099839816690817199146997983,20771653702081897117254876334659808,15578683325577255249032180760844514,18256159483010440717150310149134564,1225150123907667897115825178298178942802150,942937483754442571400451850088375141269907346016475368,10750004659414530742772284650541872218858592491,1208810588688342249004693543043269008562413,33507749008363507558419750500341999,298637885547795384210626803,1257825871763166920995336335598928042924276,1125517034489384269653276489941016061420490802700523779,88064038137256063600734378833785194520983415822597,76734430544409790058003468433990717315016251138179983305021703,4468072241212070153,301058835699517911549024522,309522645611318701143824652,2476177510334555939558418127117,2525629820908439719337287883022,16876708004474027545061297603483919,2060145019782103906996329912592,309522645665335493895428369,264781763735840319162915092,290170533230540537913678101,32321956572955123751192,32321992601750800537881,20771713132870319269855655031216410,19797979183146072394007623774640411,19797979183146072393871284064360732,11419364609377805867747980109444574352332822813,8564101457212512303560775245461622608483260702,29856974740725743986942751649831199,696982703330828668123036808334367241247009,30586745294861335454268602926536994,295011108070930515604150563,3109852884902137712962876283172,11330107182075910288519599535929376323598817573,1393966071762314178257234696002224296827175,307102579389785553017772328,11419293823334002050122013094330332944411924780,3723878398533872721526152501550,303474179122051077823404335,180784176036588914836150370941794523441,22068380863840977474162800867186996,154206675261193696308501428277889603894,2416720116099134423836301498691,295005056854223827994548549,2971186666981141018193452112198,10259567941447994312974527878638917287021648199,164843095772086630362388716330688977224,259947093583189105867462985,24339961226686310358480019850041676,251482546468226288100481358,24339961226686310160317237393922383,166173459780896683451999504693614680400,742390593652162795841890348198547321676120974089951576,222469359995307095705196889,2297839181240535336194228263258,70455412472758985807693058785398692187,24502408619624691962260516243970398,309521760131525973862291808,1546370693509470987077466575958852003043683,298640689669089370341251429,2773168248785097968404197022054,162184396292547006478831984024659958119,151546921076557315087465407751392008553,264781025523790604961159531,122303661740750168514241605513676724588,401548914429030723802943356503250341609409576458368162261194152305,2525699947904505627032187017586,163514354633383330987262670050824362356,288967363785965592708913527,1822459324789465032247671527801,137396319766231857243824705307110675236265627621761,20284846164660239679188154043832706,24340010752750362258767647353641348,11329998275099575520777111812658731975041882501,232135009168210984311363974,16227829380080046607421483184560520,149553728238847636380495741069350148495,15416473547005324375427447540619665,2535592586410618588272555956626,3486291835015143846480331151763,19797731541939723078021076520540564,8563976214690183759764965606263517004880288150,680636519618447659082907559281480765577623,2525695110135119783458046679449,24340010752750362510993420037790106,290170533932967920036911515,257528356446190116398078364,232141652194069454333057438,2535592586410618522291388586399,232140471296223759107627425,1143500081296681268200734430683144867527111684697954724,10883809126617787055816977593880102532655618470,160187552195213771642886042581772933550,19797929666752245684287226529290673,2416739461273719729719708129714,73923858245385385619517095773011655944573661146160788500847031,18824027328157957710566546867755448,2297839181092961383599183141306,18824027328157957710540156440844731,19797929612346304102956218670291390,51428123596949943808726259311628674389147098685164186026023393,25556796853301620841679832968894946,696982703330749425451641064552421783804393,221259253295808386007865835,232141652194122239212689900,664302963409806939165962981721224153733614,5665004582732921550186603573237286253338597872,3783299521305122776650426030578,766340952269140856166777972883914015435070343673715191,2080014525801965701908995551081076813109753,13425712917799651589647304401295495633835268607]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1443553379905404236490628656977101821448506645114053103118845879360695048304433360082388722356178623270735566077549657493713523311320570757334121148723481639609033702527950410361091148390664256672032451410741913253425032257956143358999300904019843765038799482281003665539862200684402331883507303402406238187022627668852191449825109241080295013070114533115589105447326851489555615296778885682874415858657940063430591910252677111439867181472424814736796377572913949463577341053396308841303906473907553864306492986861617867503405428976585519571777101543265179169571868998829990369152858985494120331165111279151229451274504866732106323634326641371910424761380548166943054201244967307428640195459808182702791199991759246040622943689523666373190166538962589307865486603056279709954527670954560775921053974648240884782051131482228459617638494623077047807147030759116358733466948177490324792712699408798672052324393730076898064939681862031738601001828172686365086700941234423422062870468425928369206670779609616371634070286800056966359725560593940657385872784843837635065881687761332667145682248272627940636442567248719862960382612031710226532456630391014563111542660888007460841711481373092069738556817016721488335673007879828454709448303522371618918240668764859857795990512647658162990823474957461264261719284980077489877338791405299244249763793548409833459016411728466436405750449994049942352994401288134865293914249507706675310039382911000077940751139522892565471673804046972434706768833148361206458950974323638775458589107156292372781975278871705616226901519932579324651521383537379298112836945951133680446291800466586158474606617095965703907528816440977915186594957091828093381019260919996271057821459287456053638507233622601729871134267080758922706139400184991099578217195263510356716827446517316189593976359220316918197218931491194374487966070629832414663616501678149802360452319725278575217498162791564013475754112713675880986403149057832258243496846692559738496790105954904963425687662005517099908813205050365540841999623252545665271382697114325527392056900115448404625462370485568415945356237135893064025225018430808150591133195499425704326993676757504170349906593695153129821585428825154016045957921610883233123216281543359039332534862825879619043196956444956325721649695340047515583136027878152288869115883699197210515404249807570592585711005803379641810447789757571580132716087641322238465713423968201822663236441445882322940417115652225571772098332565559398371084912665768621079179558306638855036065248433768077656313173696995798376935002850435429877514056314485665307052485059485201601608925008017885524033358381436749872697465461889295622508626039026533563859111791995855428923242147329430227948137394243842745594995880832886442988226710127883899065586634324031403103140570905008667169168562315458748286483227647673967365584228521623973414558228048482338133074670489796085045369489420794686048902256332962208594624018238511820698731162763118709997044281404017065115098008738881416787712654387036398168950020841438696448917249726616634578607197058472301103119467355054993101130488486613727443970113039666262609915383510619644116350833024161696755980239260696197266830424671730357779369482255800408707994695006298621244470749138034533862504214291963405202751303317669581562428645413413222171701577117339908503685480466707689722267527084856649213025299980656439318490696881497928322856648040490758426545766872061860693197195391414044949237217878014351004169329163911963999099369526459726345180401138548796469751836497567910627012509161755727595540173008998351296393050560188300123959578167054792502883631481873649881680494046544303602001180399836767461508396786326748449418802685532996323321457016812028784851079640809479645664908248002986755087637889201694453431231124302313333216494720502548922981698602269412628)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5442013464301227563433993512403014267075598850,6277847118768303687588654701027508323146713929050085038656,5709682303027043301730011855023843929941482051,299849024472097771527084627,2268149173217211279009762253396,170161873994424329635343754962667838038,1252380688629317681266148643609948043876951,23041778061239888141703923252992601,2297859734160060405607341791836,290175256731939309749279396,6277820162831970935608491578511943065168182896499859823473,11329998275099575451470603647617672799900932985,573444107652863981111854749041663051869245842590059028530444214176353591667165126113141876957309490338815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12180722307751891384376315622376640225271882104308167170376975371746020313986764917157475234323082419330936699923670215488068402448088689093230398640479400822505467200517727006215143933888932649706890239559463436926641354554642184974011695822170517778537097059004055160994235638445037077353702605695254797399373704602369475820943963646463814647108239616357940419116118101510313334062060400358070792564536449558460839519038877544956706741338148070576697705330935748656677321025963111335301364613329191329666036786492704074624524533390983972930048571755216343722205130726533759588200254451573367581382783962978342222326062288782153619642920668004489512426807119284553848444670212440452487104728359367522846396941334061360300763728489547894172356268615989468120478030217804307593764011084228509020757258708586155235405870390805987646549203712199030497929538845934868767974933099582669970486195335691430637364860608179758770287819454765769347096770952067072792953012675439830613235040900590436097819087297203576384655264214711981271514278208842984921941637024384384739856741080072554600255957266938702471110376701977291996997428678593733640133828653250474595287816710687498712705644889966401168118957061979446936704402961028259654993837491989856424847201660347382198228998736040347848574680130797331487573372097738915161407431852115047066776228530213737913049060275390268044843638520927885263529884398259052218987183879065854433079020085013475670737287324574742055902069837790678255838233776561700779006303005859955108536238209863958985088275960245620604213777795187674175010021137876125557561602197947094278666901275575970614381326271418222300950934797924276521541423885325491258580275326575271580273494556596033102480486794791018084773190270012243619358636801547381844205384178921292228824493525209323181055683082991782827789862644451496971251288383996310614533624658802485728203864248578518452909189477660741077913919871621460943559643420250567785224800226341985628148671705327799605109061589470539352361716919669833648450258904276857101757353601584220057718163824498488956777693471445754460996914712643983749677685348715898327222490483072323894563963569999089567321382512915649080223098745016412839781954068726971745071773933742942607942204164854781974897280954557281936503256478246753002029713483503090406622204213319623421244236963172034529826399637588785554012987855124779288008796374158023514719660355739869196606785845722738845564866456513831994192198290419918251833483684224139434969427864374054736856982163073678695807476489197353847250094964809897527099638469384137146891166551088120228914687412351254424080886730671647581147478212446658648584835977423073306543565002983000117041933678515018528273108330962229069224859797615136302589720391327692777249729169060216485248761408854713649)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766335469095699577100645845603727677728272034986630157,309522350517465499452087310,232141652194122239212690452,3109852876342722333381017639958,664272391165903886100738620193052010519577,91545836570,152879475585606981589370508235677637667,6277676490278754709715793091584895893695937750274178718820,37634672962157171809382,28272842530097665540471830238064992654819328419020081622757798422063783026,421287737822114271904078137769810681300572062519930906135363492983,6277859091756563977183443090199303511174528277672191499395,1226422987862893639220049489498165126164106565235174351646065929497035117998713091555973209235,766340221161689938621025708421845413474545467039685785,10750227885976458874191650348827372775607901340,28272842465922385129609431313759387143474810187326917534582832706532318368,19063861473054696994738624128004625456979996503386202866123523456132838707734352370867,396614007793197060111487627846188418358769121499257272635433819318,1897345678823412162722241974571247808864765723774035952351506933894025989051030726,1897366485214446992976107147509558609763434677523833358670336432054534763516435667,493689936186206234936309739038700952417433082229502859931340184789,93547390311206342701851429693980138284260903623895,2505894112069129972415998205144,19125044274334333780335311459031943085084983806434058862075108388543405207196577176807,28272977366042547927178057247784037429303045386158168045693526613979831533,51427510455061044236957023274817694762977539342514306038013341,21203890422930696207321919498258986190586982016866396986083941096506989982,231605383187430792115640570875106580212962160869378835965558881770932685151681,231612340619557297911744582545925627780190862446061704295723905749057270619607,34678417954237248351670129723004914861615453139668653929383576563238510040,2387028896198043255503705382362,780531672995927990211586136448351658579813819326312099890728476986985021870672172295606327975895754116707326106939372642406466366357830175202815]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24976267747723425147742870188355497475049338453863422354384037301274935936864936316720290583026599778434465652027267210898653751178632901368859255184199138432677267266078226189199232464780103554938220751827484074611312052874177026417463576065441685226968007755682553371573807674138481137842665046532413411759594968158244555218857318675427688284611296441875743097520334595549090085919045581065393845255827271934500809915701740968628542307149590717900165303803020332749905512707171736245856717382405702173971811024032581449233513876877418814562338420327222505414817646034770277937978147897815801268979098351381469460987454705465564955494944407585174999778455025906819373337324502922265314754466060829899781583906507616801779663564528051126095463818443595407046024114508295028124366728420966100637304175093313848801057593553132258210208360869926990079832330207927175752544244949248230800533669469732251957247899985345457875272566629724798242108230408618384747422640563228929841686785382536337074046796473679491532656462820229937052738331224056817188444222107792504123147486544727942212154457973644575074587248578422694995458758952657273377014213047685410045005840013876352442446426841719288242541037132431421031021557816938435623260270233428903061395934887860280187562744098009387422930598215161240081932792051619982491331969735724233609634580879267956936597525799092155909559404605576611659872285043798899154870048803657040654721965450421424756317814008694854979764740620438562282459190734977600945288044353365068224113552215402758099245954000989060739430608375080285927458002705154376927214402241767310931269167511806182216760450450693367203420295553388309123668666157500739560418519336438804902628579477367160488089233097166131048418968797340760002576671895684877021779844575360822535714971186839855178765486334788699296983166719941280156276532496842322251318143791009229013600070371021629112045238889274942994824180868357323816926274682648087031946236853528571892899772588949737540053794705992715272454019707595956021454838788554934533028794241215785978240519305656829084243180955204672189080271243811538271931382784194260335935149266240310339217828006818912649187520694525966844538701170769906874116861672861746307564849135397333838411378032265989291402844808315868116262818420125375607649686529420290837928284292749225243301963908858185876266488070854601878283604393913874783621430424349448497255845589526772742428308899668452517664073437905926946323452075946494601045767657015853501138227445247335307756872674294518380298081308871607459993116531266956182915623027892616063507705000560533802577675910470684640762762294334031922964063061440074791424906216471809617247187330354326862925686148979352332387501490516215593797069206849180663089025651292735399503253517682141116037952776212805220320428722787541076856)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766317930942230799525853648875096227815537633393549139,6277847101230150218811079097504681357909676266273337417561,10883923466810227912736184041365330220692807524,10884048717309465993393266681098314049619894143,11329998260477418460732841183290361557446303617,222469359995293901565763458,28272896438472467940502977277010376968338038015317803304582948658034417625,1875129883051187916502439101511728287466482160160121727584062885045276780068741100,11657354840911439414653541087613891855821479032286886130822143482653797330048099327999]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 384346369646136516832479802951530121194002586714824239545342286635522012520707888945301251250932793522930392136899983290714846912223377117974926898911890941844206405494369400174596369879053233842047615054371331069516005891117618586869987361079632182066260471296687164637236836456116165092757631654699134931084487981313363165007832550529220737445352781093213069207860166447971971774590614638793033091220102968979767758727241892144214409696645218217530821473367934082470547231024608661649120113039629470253843076611502004589603690540082917223084806210043344741731329212426485218513511083556158770252533086699355876853500833173789320597131867370914333272606285927142806731853449743079961908639638788825493722044357521804496725119657782651707047451408580466697239109842451575537599512493923725628506232471957474062470298804997048155035599681072909464731506723578588564385470087939382180014880707211282753867315224532096204836367819203281595361806330674105470658947945594364286237749212054369942227038984268483234682806640594363406872624442344804734025563260014277360254253649986632194210499220811973501320413262883842061114219177479993562990450854630437421067145872183469836009928596278476558154783128999891754267138458244523774919029404231431817033641506151078307999724284453870708573226738270845015512227517651032966822733253857643989091898136093592599932169607427111679291538189587106680832008751929234128311901824633749327026675032059777406921348633328345793980522761135807082924613629395067976158010612819282719035725358408386599243613248315136121139244903893382883000333375524054265830593623942284190121239084742883898220672396503803238554840567293835485364350463184357558761328129147767071049971124703391695066181384339880475457097592470079672887783610759087074787003524516687686859486628287130051120993938225559979541976008320941788373845468011475742823995619888119948044777368291600481043902615997689631613486044486649591145377030432148693402969206333133198415849481872426938130489713616799470600304423555360531930326017214587697055237112701262795654063995366015474041643590763387077595236738190501651179424661719524677780532368632988683617258267562238202043802291268335401086797204609849606312978362818932991845673027547845202922978024910304753496142552256324989742379866828494861930324521999132416743432930423974537327388484732646410517210953764556391712855840527709504131434818045980191151664429506423724705906697618457651890003186847860565362398730356009951787159619396530823077261981326062122720726218471347671781846467654005341424560886447269687889504915374266847758143678562420262918968815649305921249516950654460835988041820294040472878007786868354986330192144966979051613615092860692160991916911180674777944)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [162183016791570212783386305151581823158,93544669304471533145146767903951050981097625002240,61149518437970387446862592061469237505,19797741476890780271250157168894210,299849024472097779043279107,2297893587181972508024955379975,180782877922809766273437100696511193352,305893801810840989211926793,2535607093520453959427827048714,2060145021258005580073203573004,307100218206544118195167502,12132607291622109019938363444957610760282185999,25475964284228668315058909844971792,2505862679259589916954194649362,19797929608717460338546900405559574,2387025266911773189790659453207,287752387272158597237547288,305893801810869588326654234,305893801954967178574831902,3723878398533872699523302990111,2476171464524974373866021658912,3525939764424463910002217853217,17688360975802274486960473976152356,24339961226686310160317237124538661,10304702164989264179208858186850598,24340010744287881575528233358893352,232139436386788674066751785,29856974723799011120373950611497258,301049243176385011509764396,156867484299498982837296319194938220846,297423793973223811311673648,280497946928776286155481393,1372180688714170281161430970728140613493042,276877220794718876200476979,297423793991242609478181172,3723878398533656513543022616885,20284846164660682256897749648843068,3723878398533818643129607954751,2456354751309061566943063712066,3733733552221550857218802590019,18499736590530773621099648954540357,31731822944967077962057,379619974628471217819820363,4169522303648096662102211699058,93547479214702095701487954995395562392852658299263,6277865078067270484575090036410348897359682530409660195291,1328622551013761495000039131164962568806877,304677644092602646525288926,152214456206952561939174475619861996008,51428270719523060680136477595248518033880846316083510397280747,43402171584542712256866310296051924089341871252575090142418151106465178095,24339961177120203982164851285926384,5823967228387742956392385834583372841267280695019356642076126991294964,34076666754817412003649485460644342,37105514002645346877168803767634183607674660431558481846280718886153986559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 581220502152052816148573708442445008859007873495297450694335631318942321150945758033910392799017168084046571312892008259132128549151583341801390364143219102627559886520516016854217087397558872881032454787150332616131421071245908457662030754073093065353228649513309190051868035096404517774666411553767706288746402433219206746616368487682341523853529148166436469879598946546911954166723520099365314358948752581929465300003777912792364704374219571228187701022327641900394972858360282839153468611409391039074277143635927872318378268780356051604675690594282841886520610734902256648296176719867172780907192378031493699091638303545899479812092534941692295945961755169398407818002587290671252888899330780193802363295059841933154530204609757933956966566045735404017923796114432969721621476397035493762503848236095922531545897240062090031472713022039542266850987072136175476285204723603659789682740670220921866300908558275833878457430913329166947697541727181407673896228973720575923001648099834523151950833588317175406305654764170428204437158743016253561116372341470302275943069501812522609132829065187002727195380874559724553067468055694522099835582064156993398819497815175150948910176305202234294869736553136457901510182251215774714948074467350862208212468758799055470447209781378504342511481352778962808875282458022094259308286958001292605826452141800805058634615200118107758128182030280536769124275101745133663820922699970257813563619291274295565396309286911543293737186315415273759171212149304306780748467091579769030011460939136853684390761456716378462702724008175345608904678210369597777531638138391383175590589577578888425950739968801755723658378560268884150844905761033980675967402265762578609537060510710108457508106690294600233430647859915255193662401668866958411950926742361430436892153808110161195469728131733410618025238560344531545677742294711377333970826341453735029345741802000618243255498228770049729528829380681030516576110589985640439450240119786314474026840420533488323406788162752370239096401754450558699184690859470369719522917741240819933951334320428703937299042707348959199850247842149006489883053364189241914193363875386757219171166630081631921978041261439308931218019345791075691768860029757204930806019242632599210209064102106790432578721761663161625330711731688797116585390100889011013139906100534356975126496844709553622475200718536041021473374732100739643418568430079171531382597781265493058943586364446580109450133762640365042014852752152646818342794010172338775214712579187592717969511605142000048051142830939947957892735007226724757776848048725057799745870185107231654325199517975136315120101535847710680661516203659037748084311260635950741268656337287533759608162352294144422704028514443689635892901872561251004385101014291417580471660560814875649969678731208334939676322009928528844360309487804750366986357446578215004199516399758091575158452735527774562963645513989516208085364910316545986278888866912717246078594351890405851861550664079300860629132396551095324958938913836208)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3723878398533656460770491015815,308310325320554328553398995,766340951912328932990288002645941696666657659428971222,11240904201946239534567874542024647284098212569,355440572648317116497339099,2159214077718256376809477120733,175075022477889245900106099265061584411300928919361182943897624051632037828073268896899809,11374757677786755202008910901901701267931210474,7356864657108652269365480748969000631875487073963955331825,102316087614380915584058037888102841990663971316468,23041411592298500830354557450461948,383168100681519850050100724655469582035296243514385165,6277865060162269740946139769424125050045644334330050159545,3451292823061223649703604781907463928497203582855296832904730447356901,1388520222310665423293361029547768007369707,1241477690800971046290724742838595496485868,15543241093599655513887733275324205916248936987244456386023057271350355652189873415167]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 243762176218736116799213192538497782661041503641697258644300824813100430893515967480438799967310645885235991121473855898298469990578049604770832572893685489160168136211617000271950942619863321629072257287406952986026121934842623008793195575244561730120544133799629710719636601888950156746291810993740205434981797509596764187692102962457152144526066951064528581342349978772961194961344424157698364931738320226674299890962870092634442307137729290827231629743900924588113344758246794086681413521298683871932366706282876007161320315245535717224284461086672279465177192316833728324783516316797649530533106873449815095359214386458389438591569787678323169618073909672131778103034390107806793542671138107484546229741062153290131014871294787718587252501349181862242698685682283664866688528916570083328638066087402381618206815434091409351040232576338151463325873647558917987003474705278963099849136156919702551104232485044725298649798144414019303664345102560861618896351199537833754846119850881061545438980560171945331075865682325354648198519065738038863931402208246715486202634635040232403207791007195426717014551895701847451236328828041122121874861967521210880036392033958898374656557532189819707909796163681080789501887523315174250604834166524988930351370827265821754950839454015498266502917123775862547714313542264819493787371812997114045503746351040614015681185451382349984382151778603820286418948832456164824561845641089688048188487025637996101686028655516182761692251886045825210926980759033115628942130695954283650969880972297902305935313430226550973906421824894709506609985688953622808717186390787823552214906870070429057694469316703245924251815415879839930667563033648709956783129158683822406548877826738499859265207263237664413945703469521910549293084282203086125419796480058783190276887230001815777708770061496864868479636848307405314230688718111675892974114604061886311833692430580455397529398860568586726148092732617254484556560457344039778729311390493914911587390815338838786179917617933200501710518452814345709113129392137713302466505539840407866302136950510564706240790363201940533136808538578390642178237390689062892014565225913224925583962049216831941115630255030628514086223066201241111135220975986604003319607072117163719290649332756631062747540855746704732347223470100871272628021428434902154018224477200534025847522657685260464134343784381875955945227917170349414358720210622522125910923596665372182026256439835833923316057563513460993666521709991600754918625483223850189239472931360125148649897678187282275647124339250129810060727392143820109497834169237165542554310404584022735558726256613552971551371782427366995019901291197661534944182832917431721322038003612399243432495559968207070186621329446964752764438288628959315806615128982718695354671513332344035126632259068435036244497)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3525789855851890149130914538590,29856974723799454148540266781779096,766340949726839567986589327322280445518941121095312762,32026880723170248697211,232135009168210983774365052,20284846164661863190820631143327102,19797890041791246993900453969012095,23285474029140240721545706242745731,19960278077684648135623458087249284,1219710258334838891068355997659837873005959,23041778061239887655308564011525513,12489680591534613516787882594708682994537506192,2971186667128732985183248459154,598938176717083698697919056325898242925972,279289906697023172663289238,3723878399419406447471489754519,4103816290599479792122311665905450514641462683,2822643538544131416004001146269,309518217960358054099690911,2505867516734332337680407635360,37783417923224175551906,10973262587139491819096032550400008889999762851,18824057038719933631408865756587428,1383067065187906646401663890903797273208230,309522350283232149005575591,3773396000990821726650061563304,2416734624242149623488997402028,257527913670269359289574829,27585225986601521151314490605479342,696982703330798934589404045295049274860977,16772011610451488073078474793501454906436494771,2337507670653596796545680418230,379621450331966111025309114,680636520592132038016979820284234238830012,3451189148238760115431265124175951435483940547436846075502401952851394,281709381649680333206660547,2505877188731221047669367514565,2104890339212517087577087648079106695693091616453428792507556073905550794731070924,2693854246192123169167184012752,3109858921119466405711731140050,276871021986040802896422357,11330118039870736900258375333520554983353329112,295010370147117773814408665,257528208872237526721668570,3109858920971676286937010709980,32026394321216353248733,24096701077766579878466458955326943,304684285785520988619187680,290177175950145438522713569,304677644146914148392281570,30107896884559181424099,290170534095339431124182500,275659882268902548737271269,34535655966782994687462,34535655960183509001703,290170534095326230542198248,232139881090491989481661929,23024130987472599819754,232141652194122239212692971,127614163670267267549047601204593567212,4040868417038939800034238014957,3882412092010411124847150114286,3931929693581826335843115083247,3852701531067561998249571132912,475136182460442759760324081,470300479181984243061499378,484807589017359793157973491,489643292295818309856798196,494478995574276826555622901,479971885738901276459148790,153831611512212482411082175946767392982442114098679,127614488228435007823202363516091770360,1045417887567339569577760021473262769186297,127614488347291760180426065305875260922,35422018535405177447931,304677644146914148392281596,1045417887567408911149496810346698888619517,479971885738956260898907646,34978377824552023926271]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 285852129418388495789896631581553481686853560626844531942067512428653348197136533769583168835334607751124152155741882702767555505671795093391197329853119749397968267210283400424122488117219944401749295055684372993973897814664281290107811800594278649448453911967475556055241239597402240696809667668451981410199313466139549761576760556697624533460769497009363080370337198393037470054253768305353093217493000580698278382644794792656340323034726591180225535529616228073701368457352523368283151079942376389841725932744009463661505281396769753936660224353044443522487880697674077014908067280471687056238050964560279893269812676902851895537130078391843039962260583662751496428625211264163698572112793307496665244116908171011845058174032711513241579526312647325736458099527675338501507964632848212137169284139588246963799920000863395414901690174152698975734495955017027701612399570246039300155900202789552613578125281777195071083675469917882215117935306703866399431611869196920863337019372771850565733551391408586086462963973209657847740350302579280472571834775865527404038408441885100791713769922380131019063420849222483624339431963057617803893426676860123439604326835669497852471792680010052177300453107497959888982423302205971413649846186084096940461221971671161480432901812239547699457016771594094799199230819784808537408776977599716810668711548553118420397063666209428135846652362842211513408598874421269749960393603511463776270496462381568804571353519339189747481767503093702836038332759113902186538996995311902147484101739594952121418984371873978542374991320823364546912528653430512022990895178756054282828141220735135508042153075999433748103108830736547365259296410350645606488027317720280214523515799487764682624013940931406139363440476325434258845810651732666374458903858828471809632103087809709159778140591607419750200442023001596752045027174924927009301523580836818915260529464080536999972230306483993335896352796032046423016906561246763088527656728094626011791939064026487089228235014946383828011523932197499282310726533627581568484232084531372614935536002053282500740015750414497552622371724892237007711746524929099155639488750718740474909384179383912385773442734004585451096818980592252644757547525385957663418555366894804814465084965153789733432925196439994096668485946503182033048207003387290502296093247815973680833776281197629032615156910399467427959393596473603603085902961126429507149781719837241416409059916099910590140191981409082598287516262899412553803823899826654246754624558888900821933879888033638172870478332281273151497221501102485783732657008335914495699794126663665364567573510984648609859378709624542210770842079365433199086365728855110127648290761046527989532035992708343068386028048713774876043556606773194614926264318678388228104810397509018897084153224214397025025644870216045338072053594833551554025622142240180494817064075772829872234844147590139320726180865278435151366562001712225855479405581624571984722682933295178585478136194679213868541354027210646844618411144202287740020309474363381465555359359839477797916410473831689558018393914139554102525591474254647322479613)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [34977837320018503050752,19797741476888418943878138688873987,10973262587139491819096032550291913697477961222,152878502029946006309082059179198260743,356661452138209100639118856,19797454239743702809986264134231563,24339485793635942417332294083847693,12668151856764901040919700976681577543887103503,305893801918962566251750929,3109777922941762106782305297938,93547434880005702458925881360192491705283061917205,15577900838654786720336648629003798,1128489725072759962748196796578208038122426747088348698,493270070439323704448001563,473927257325489637652702748,479971886423562783526233629,470300479866645750128584222,484807589702021300225058336,493270070511390095652693537,478762960676014545556219426,470300479938712141333276196,475136183217170658032100901,3922026174300831204135430170150,18778272889674375294321554681001848232334665255,15577940457572337426774320805455400,127614488228418078286394785477276640809,493270070889756234952484395,15700770051611886245980391699095934060528150061,15577940472081513693895267054528046,15577900837447484358381668963329586,1065633463011266193284556660402461023484152852896687667,2221589275597110196060186142749233854948916,17663899903462152412705524966457129198620157493,127614488228443470303939665923268060726,127612865457386420790940138070851331639,127614163670260012813358161926816867896,127614163670250338012240014369685284409,127616192158830149749253019072460203579,127615705321573701272928588130626446909,127614975214273275823504801724095735358,127614487970920505485937615154801190463,127613190015554162245758587489891788354,127615056294389252417695153436982519363,2416734624242149630103517406789,232139438260319105475585606,304677641894839427003229767,152215023827184312238058231641702213192,1383075042016412920180415109650096919062093,229722915021074664740660814,287758586387105632583099983,3990493394476116803882621463484874543175963117423198635011314168014418,64475022336393367392896024818330773081,1901694737906393241536258123357,3922026174891271129682211677799,392929226726647975880304232,3109834742898240070094595466858,245252951073917751644234977377365829232,85080896402679372780652826090961938033,162184639830034396645680959728705971827,1045427857994331760828421415919029540431482,83085512609118574784933910580807902844,276877220668611490638079613,232141652194069454333060734,28272141502371922865612923896981627307470897861042432268830833161240356479,1045407252607419697117254348741386464306816,1377629194755591236724185251129220162791042,295012731564574978445977219,124236203290914854579896446159039361037047859127940,75110144357079076757814538012160075398,19797810808792143628950065310082695,37340443892466804991625,2535607094258269659375781160589,279812878904908067903166835543838959248,2436488466673677744489529845393,1045407251633814501615145968541348053558930,1045414564497419437977711196818509964846740,1065687541961631483606607740951063230391115315319285405,77103905656923706592079835640368342688,127615948720404558945980304582896527010,2535592586705766480248910161571,2436557382677474330521583986340,270827720638989863851304614,297422908529495077502527144,4248862899214938095818191677097,20771653702077027014623828322690734,3783299521305050683868794791599,24339891873029890508270741239015089,92816327156866918794835017897283557338214331066040,19797889998264751588655474400470713,309521760167592153471821499,304677643065920479614215868,93547479546857567524520502967971803527839548974784,10142234890049179077453326530684609,278084522940520854758368962,33945864616762796943046,36749337333016076428999,270827720116697672877876936,2387027691404438459362821809865,309522645737445873887749834,33797732176031713470155,31879811257309774587596,31436548934596890371789,302267762221753456221333198,454573966659204268369422031,276876482852898336198141648,301058836402119036642305745,379611415068972046080714451,309522350535453520957974228,276872349863344127520417493,2416739454484507192292116965078,2258268626773776076794390750935,2535602256783509215467315275480,1219699623861904832696300784993912408254169,22068380863841420268078161786578650,134466714812128183962165196836142137677095854679772,1372178029771351357195844559624349263767262,9367187478373854858789028370464568962913897372063280080609,479958603903050614404359907,301056917940763960295827173,281713514368987754022610662,2268149173217211279009762813671,291380788206617160766236392,1383067062104277129093367626186890690045678,2694010198065413158121932990191,2387036148129485328607315797744,10304662521891426229021343541241594,73112570400034631041100810131044083451,5174360963117194438887455758878790776087783167,500936855043853420011245967674161800816384,2387030107042468368983256999682,1312271049821390833731057080786526236845827,34387865826016434923269,1339493639824192159481281894830418715223823,10304662544862787635142154567591698,152877447344653870125252154419914483477,2505894113692605609086530791191,20528066697087207410053971615688475,305892030635161947978442525,309521760167585556402054942,3783299521305122719464814520096,232141652194069454333060897,31731660751601301825316,10298944755892027024390462344463078662404712741982819198760,4103816290599479792122311665905450514641626921,9817805478960702360943495173941037,309522645683327904588474158,84415795418963151149918903067333928751,28272141502371922865612923895911169759869945010187056135768836175787763504,341072159973286874863584749133249321829968049740100075183966814407378959378230,1045407252607419697117254348741388343617336,64474454428924465145944010310200108858,327647233224185898717947707,30505942512520507678364206554195773,8337613895966822371846234241657208930435268753062252554049,309521760131561158234908482,84415795537760665108909697530328295239,80426488313890668384054814424259045194,104510035373382395821664052612957919237990045493074,1017742977359196266789994547740539866166247951417386835,188757596781148724917920911364494763862,280503998127444381971785562,2416750341606096287780224247644,33059159526048434792286,34535655960184314308447,280504588423245939216590689,33945864616762796943204,309520579377813059704203120,2535573241236033231804097734514,2931578636551375060898769282932,430394269459054414750066549,276872350151616307126085495,1306842482686674560739539740471879649372026,3723869935610197326985517901691,17525873885363507408488817056032636,305892030851352330064144253,36750364191117461694336,850126277130887640697741740009073717425944458389170049,1143455502731183454441371067261949032744701708780644227,29856974723800044570508589658253188,232140471296223759107630981,36454369591613561251719,1344956104625837779764240992115897153890193,4129915476241084129444900546452,19554144555080691660574682469377947,2990990087325772395229620807581,305893801954967178574833570,33207904783999414314916,2535592586705766442863904204709,17282514680680630194533435485202342,305893801810869579735672743,162183666145628870042941772387797968809,2387028900330870629520073467819,23041778044314926414897535674623916,34536232493511633545134,2278081712621664011293913261999,2466254643222392087803586422705,2416730997464690779610332047282,127614488258160077204052438973808289715,2119595160757989855887989155764,766340221563206829940380081576651560845925394345797559,11419370061872261482389085437699787674323691460,421299992196077076450801868510599339565440924686870958472653973449,20771693319792145966167121294960586,1045415228786770024964078385263516754454475,1393956765138023519500501265801823294072782,278084375564744252951898063,2278081712621916259063003359184,1219719562930948034764309080835206035482580,305895277352188717333227477,20771653642838333651953298668791766,165508034338052763787078203909886453719,29856974723799011426673701659518936,1143455502731183454441776784789545631528675838464567257,301058098604442271745058779,2278051485786518513479669786588,86238811541763033895174855181273635411150105487327,305893211515041631793326048,309522645683385090199988194,23041659202071155018391145358698467,2505873561363520493809108527076,10225384980892886479369847773551412487502151509186802788345,2317700629729882789383269001210,2268163682245922360590442964987,585859887291173629971862592000841843624985845897516611467438106623]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8176204750173501096905754618267408256584533803127266137975581991345672137267175301043505256285049618615517464321229905187861830814529452169936063726630695480353645438213072897861344005111024768369310450000889039073329647608915406322618474493169068373818206916566683145574761007227554247799719187962012001976852843438726755685433081908048000683554390626475146955549479127866147689874725824934813794634673123872066673453069881764290176550539946316300614936256840190899566125706235116382009112608075879188133988817665578276037876720632814690198531730994739994421402726604302442031262106746708695917698318456214215934176376713717900554200678282820230181467065294460700273804874639045363310148436174653083611139230948189112337264226276414365586249687649537236242461408508931592940004111984463239809907867323955644577499210799452769462133928864058884747435539175539051067303397216480748735258314599558816115880109352048906525455490296472095580702444125952236090579547986600593582848693654767972871914689195278041364729353603044381943312911052190606509273156990104351144735485042490308109694321788279435862810459517026858308841774316695651008581426673611597989297043240659042280114944871667596154525095358812019051866837797588983960001786003856369417836235881193880777547240474798515569343124636656474657441265407329219457280729557898467191845960706090635365090276859944813405770520048097129642681736915535114452557792343453968660208111059198159683738825253326247151698961233922061045562499783943928067261240336639007626023932364431216551336857015576124091293338099947032690515844737931934948348906850139500865908496153248498556266338521562563711977048524564190160677244426857852032455392285197686581835550422760618748719153197109488374175430324947554859370219324294362491263628515011822945000277728120176843291177719718281483307406704400035644056241362547416322440677411465810023366087265856732890782891223142501545133420675561453454149133052891101576013306378932896059199627482388562530266826578535611118128278836080814425120244360171553945511131357797073787610876018936095271423730783549957545660338397814909471110935893089266438925158484874994121950682191175933800035509784308416380217681970708509253052976782532301766413748667099801320341677961976516132832949991691522719592567265551540777593023176195194727002800212214110308662020084654392877581811746458447127749291598767617734371176778317115353334724881944920778659096270794181384187062956604705665592398866192834721150272589505836253320607130957091919504855076831554400361102540491818727607155570000604601328343286905368565870909640146003034699899922390785451339526652343998582913933567201476346207303073678035395211897850603799364277888511253087951174019780775086566759043837588231155025186837187382664379857531178238288290367647992490372753202127624214989302952206846079459469298145860983928270635264363915014432376326204691793917904282611112894810031183578302519766749250075934181592921093145399054821561615040309003703115579297893148906703754944437545644276342019409340812082565112682989356696504764438130405043353722475650353190392494533840581654033339152896926543930793163246268473457877441813991882028220629602585240432003402077593105394514672838086188684131717123733932626655178782836516799373037221481173316558501337306065747820419466898832002795725393025388976007403800623183903822819257683194473191220380352378975917123796655505453889707434170133726328666142082420391030287525306207167619289163346391459012932257370735440339117921817329102869706730303151888511104941701290282879221275056230860338053369998743751523811712350310545556421636921293241017328153259040881878411338962802398665072731106608061164350820748841806382655829452388931947082665220662305242980456448423967764141605103542198703239950820462386258162612069934137707011365951670)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10304583293725074771731227631069184,2466254644403037800105506777089,127613189946229520045777292095541127171,1328614574347375814909092237896666904012807,301056475002731210129549321,297428516934256602317957131,15577940461200443051191518370637837,160187552195221026231001738207953954841,10750004655426765576261520853733520061375719451,51426725808363558582040787637121376885440558032967313126238246,10884075913310527343707851960012788206877550632,8564488069162778962367662628944408542424606816,2387030109404047977767654926442,2297839181092961379203284510828,1272149491666300455630629935343632341795548090330327153,2139382857244736059171473205362,10304662541230402149902887970318461,3451289524619432044371155678140530307939893850347712510819186118666549,2060175245436675725923900107095,1419778164646310775632334888085050007322979707175351914684448056739508740077277892614391249345330865714533937771993924982187009583498,95279699761416845196540845992513082587538261265591022538021713954276125190184951914112606237823404421823434930515797885993882244716450884086,568964344328201678623512648455033085587633098534361033144491896339991805949535321962674076235683672435199]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 166234696362668669797965015444168181229158965987020429501729257265193011798215762747208058913009854809218107447336384225825564202886358754197723330136745913573467535851668876683205086430270967359223185793521820728075648296387768995462104553072224414703737758308464042462980783238602509956388481598960442477624829598391266855931473052164149830123290232826093412231394272653110978358444483861845767053220692651460942042877956629276108741552478170378550270288383504904215223749879960543813280344824091401001967267952600231083195802487497997577889399533507236736503487508190091643332473154298181076349217364497255476596008192741067997355970414447050514367866428751837115491641714022847572242958012477388891720958175404839705842814258678829671834461053042157873701155616423147653467285255648566315058629090266850082015054951658069477237523698479972592366518573833913822856558658755913009039683254735316776197127645676177408407948711783400979968259221826055169033805437323640864349012170286059102146759943408127315905131715133018246877400835312196200780159405981433458296919534576767491441811002340442107063704303047366043532682625940180205036066141707929904584860706506185191657567163984814303685396283592486560612624029821279248803346392131092090460462884606768919336018909686712864404760292248580511751603272889954223260204949539660830359732483573222212185960120347395758534528916442709436742269165699253749194171823130149512400079831381417135887524905378669047539888748738369049895955534329062374476920319759543208906868083094921047957541370829551806649051473178801435516892831259381504110541715836891515280816368195891030263165871136925075102578860314662578353430746679431426214197794183081230641203741957431798169035938432810892379024189499301278118530492329318269294643005376223362685379422436059997574023887627344257087543782992156477642344766133960289786971169940353612764545871417679378364771249910961955911997754180655473480744345947816701156937489186945741629559568348878611831813302138564897165077955740739048472764636520753523247512226359921165841279943121801548876013417100714050425948419635181650576642561543649853971560021613777975243150854374873152274944024846821014244199455154411300860600625601370700547391596227498919039845755603004539277778714297384446971488832893434228761324251407849930283726366191449036656326367128051379482062838065510322378316090304790543472904828413824421355156501903225834579768907278370636403590293221280913604544759878911406479529120522712500966484910852844818955498314337637177130257740930180759085025533608812916159170541226712118417684032049073390507390794775656442459296619527353305255495193140812560032036494693759343636031897370062360496740857779649924663169522807451125159041203330023339289043475258527418605883725313346487558679327847218364375917461263100033455382472124847606091457234532670014266190)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3451289524619432044371155678140536289709263797712960623038324395649615,516739857724667060795242380432227464010480251679430358878768769712,6866154776144245152972642761030303193004241999713733847734,3451289524619432044371155678140530305343616622122443846206148897057601,1897366485104019051427458126919581982026747001600043053456324849962267884240415620,127330109414414334086842529812249509209239434995394379930486685932877761671102629272759232,263545473816782009303247980942907669202686159383774923008038474643900246423377590508404756373015597918002771826155351292847982267584128741656213923157756401968633490425,5149665776014827404865827928749429107768843511185825984867664648973311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7736540119013806704945796590161285572384248825992157351816355772123038428731127966160920206500043166138377926809399662240212805609490524204718094746128254314158215444770798943982487457152453116208728209178552455815710163397161926547537334438878756443993200231063486708741854336405325409473109727587477376591378571626275669225594093019837008272534537117744443319539261785495864231028258218938330188750899562960271463164168153838377873083560113664183081050538386330366415060428483615391690925520394718887277660505883616946559539881936474449700210906516810945847841474351053948661101013510610295166410624779808900010909502060582873709055746815838369286476099239667308904591753719663876051978768789597904531766856501025587811043597164448150273381251284640378493208713287933921868521485804049732393135505491568139262851138024148427044395796618967835951774868939658492126320362078347101076538358684964238685577484120610120674501881720237903544278043570053967177654704139599436995935191817874616397511329838210093925283566926427547140001778823582222544465094823174136539109843016909553236910234980314885151907624888024279178917921962845499107332434949774795286728909156938745930270535174195878698225096636887121718801401572735655565010612839597438906668908542380214271401101755039466038906902857049895880156939513796443028254065995234914938806221729060216222619140675623400804194568568533807626433897726448466822655666630161902560711033006690290068509728385208465130265559582900206228905155929975435621035459826934818983073036584606471378143361116619026972922714959499484836312620798529418390140462095045413434659204082647888227729882826173644565542865432007457325947846936683663976307303439233249367687718315315300003837334462985884523649799657398457693810877158918005531425992660958105095938350348097825343405465640195634771750127814836908666997465004157548094322351004213454655061416509589332726551246952209571703684089704820219431395428868983073856974206974284168458985210177044021168895274823829011730784696733811556993558581858417277238131513953503049364305820477563840000543510720301284732297381444545460380558662814130049967683009003233071547382802104818133946781945049361440600638570588652728304445988028343933366789187911193615111422675747213055940167132417815649547062409948428226007445533632201494862430473627166041675103430453840910385160249648317720464956978459241582512595307134743183572703629350367786912179897480958883776767344979898107976739736907657321325910963957903359406773241195293187725896369608760194359297763935000189951586684606112368960622661141293735637649546340141470297686715891062718273587530418038760102789586150166719785371468571944345254761790455607403154061070287245915732078779224327809410011294226378)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421299990798270513228900839616763953289015700942681133570086317120,1339493639824192166734984476549376546712646,421299990798270513228900839620087023278477990624940651220787178615,109983440222614745822390717655264874065014176001153,3451289533860208534253013109551050011143260002472114270090157322317181,13600105265243769773603208414408305987896243224315399179263235575428335950765782543768,315254231956826064060020343790461385572306631590910510532105087235618151798885458669670976223948906351688611376147904,15543226246876749766460269752471860921064995215601689770803183203575685243258750414335]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 419806960296536758528193234436358572060353861764897876534856570980051900039800371911085915625700069426579653022979777483431999359862653835485392201280705069669199222596987596575576203479926953349582206639663351134056921591822901668802607224313445645687804125743945666426468634820679603421231285419049250190324108772083485918549911805595233417808245816240940323908965599658942936077269955155941369542520588321704853605520939287813335997792612459233351858263590076324342966906139921244808207376582790550766920053301607537279049085127686224254847579879466046233721129681410937047542148305106782392469789673570004645617711235954406915223035522180044670747783253688101522076910468030291374991468330933090505857716706366558230332575257338886337760920978250469656456477392394678765272246322066909500400395498072677489455081624298290800554546287095923186743379184068993282794968485953416657623843712307854271246929769124269268550377501054017681850034071779278724458747342282460487599888356031536152593431327157319397198915273863231347283154407744634316546393371352738057732124612814356387412868654971258056138844739980843104701751075508406019328054286854262039010192348274836552047790930071399227508231901579772291920520412424486381369042856288643165098574373135253822153749122926879500501284234123117708804838572164308175887697948891823849882954243387472473977067281921436436330609026020495369347331281772877310257793035085424523791765352797742124406295207078871105101763644126621114419556287955338159053340824249710992061842138649835587725970079219635304429343651470964058856031576488296214685100566007949656248074690285328832803732490369865710664499515214265333031857076412814108490704865170905969594827821662331512830818147056225786528773944112658584510121193485151533785723558269637372089646530737536953395609903524240989013883132554515207697028610018626019383570883366136892893946231860652299450972746446311537376604265382122865143333149961110329548017011206403134129243205773918052289708427955998941123829794415568060236208278109469624126638451691346908015565786578902473597788929395003856291573531495955063343578156663534420562699567416338229443263252083437829433064928515215533728167899462105927092832865257071255060197434380438214122055571762297153498398475890212829468818391374764169834149532834500639828834599600394079338810261046660403878856114681761527402499449153402142556570121319065570386234935178556206972567157878898046460273180095487651090041202256951317639178258208444169461674841520714870419484679061205282320900766758435615650008508066093299807400448518956124872476253234339264458053272640915749304667605073305752056255718767821164788457024015881022740584296450422695287183000889396917985439882953013223580616679131797950455096)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428221532992006009387309522475724078402133627941490145537577,18580588895314337353836856132775466,2466258271770936576136882171435,162184964378319172772299240758690459180,152214456147506048331223300772145933872,766317930942230799526827362992405686235723638047157824,4209129131350365186308995198530,19959792747151953893161249061416516,2773112635984218767575747276358,1901697160481083564572575280712,406213244093423620266143305,127614163769315770942235457518901407308,9023908477219271257416651150680547895587367627854975610445,301056917940763960295829071,20771713132870319269855655031221841,4817527259872215459177427962882503084426276438,628645817923147345304859277226049409872642936396406778038485691991,301056475002685020172201560,270832296386564773354942054,307103760558005563345088104,3367343201196612523255367609966,307100070975003648596127346,5397422868256576222942592220829287417857486460,17525953113524102995263365086457469,8337350470526535882882504191662732401878291071898101100159,3451189148238760115431265124012591969282118438917103175788243435695745,20771653708127116889460541627575940,127614488327484718075958299018947341957,297423793991242603572080262,301056475146855194298429063,278086146560290307428069004,163510622254011585923719047870001720973,1125496570611628648286926664311391992132230539496271502,10883961592393515176935653098496457722015264403,30505942512520507390133830403010197,7133802969120091798,28337495925805704818328,170161387176995477216642407554929929882,3723878398533314187198811385499,20528284579370858365524947104706208,2228535091959790844648171515555,7700155614073008429501063037520241354023351669668073877157,249917580774117165003100735619352637094,11419359166853939355964118993242548166002224809,20284846164660239679130973533744810,168165922333020803450406572100442664622,275667556979220712499293871,17282514677053410103883984028053168,57051008714803049815518701918399736973917774396166140147936946,7356553320717899165672511295108753060225588050352497667769,23042055352555132662802367977926330,83083646369913287366921568327295610558,2416734624242149627904492613314,162184477570773288781391506868415770316,127614163670260012812997849763612896979,850126276729398003873919103618080718301045110111350486,4868362669401098509501331524857565,20771653642838333147411576436436703,30108059047133531516640,281713513864487812422708961,265995560126506518563172070,10973213573183211160505448235529470361869496049,138255290126095239829295029126491549429,2268172147087842946219788742392,2495919260851520703634592935673,170161711576683920953522681025149284093,24340129586531653170197406130941699,2060180084238845059237222297348,37340732067866298298119,277152800152191964793673475789429550856,83085512609118574784699723400453336841,35049261689694742664409618054459148,2416744297419774144188091248397,257529537037775644066328334,1219699624348603412049032042979704496434964,139581970548240167778537205173176538089241284914965,162183341567628693137008206865257901847,28558900489821015503961362915045145,10883809126617787026114881788315621924576177948,1219699624023916409071173391831347541880614,1393966072005861603024132571674604741930791,93547211605759713334010256565890846701260237090628,1267801728500530117955602394949,1143455502731183454441776556984396787501333103565582150,20284846146524433545214508183236423,132938378350958520846643255107402084170,20284826335856732030056890752544587,1901694739825431200318865026892,286549217377184087279677263,272039156062756743654944592,252695752418821783437717329,286549955661304589926707026,232139881090491981160165203,36602538098514862845780,2367224277700905151633784057685,232139880982352813545140055,20771544752475598870049586455523160,19311191453972050033440985976942425,20771544757314843923370255388258138,20771544757311302148508103154347867,20771524945434970303965188069535580,20771544757314844211635815912058717,308311357635548745169907550,308311358410205264472977247,305893211623070826770739040,301056917976744357328334689,308311358338147670435049314,281713809678976314161246051,305893211082638871486279524,305893211514984435713847141,281713809012392991775534950,288967363930093960963305319,232139881108508578425089896,288967954225904319668957033,281709381793815301483147114,281713514026667976542924651,252695162123011424732065644,252695752581054724116066157,272039155990699149617016686,11419337376151220355673592635382968086162747247,272039155828466208938667888,288968250112437221305888625,286549807745052040023256946,288967659384281298372669299,288967659078003538362642292,232139881108455801866956661,232139881000369410810064758,11330139853836081790290044898765171140096700279,20528096412485771998985362654375800,10348727360116975758733568548100209489991446393,2446454857919072623128967950202,170159439827960020023282948350639353723,133602992210154540225401325360999575420,170159439808151770468897249323078659965,20771713111114525105770312188833662,307100218206544116047687551,127620736111930560668041601241388691328,170161711586566885986520914227554692993,275663424097700137112973186,19148862845247819802993957906952067,20771713137706022548300964974047108,20771653708127116511140561415057285,170159439808144518242739642991279878022,1393965406012540971747468137274878564773767,232138551825811649395601288,20771693325829690703744855749701513,305893211316826052109545354,20528066682576998107303284540714891,16308959019703579126715502542466956,170160332352994814249219490052401278861,2287990064949570415098832367502,1372174041925074999341590952521887437467535,20528126123041697027492330713657232,163513867845643279289433262674984054673,170160494651914738939493887918433382290,20771653653719994248053072729223059,20771713129249887653122488771030932,170161711527160271210531911603671019413,158193710270861039590789947752322183062,15578703138663398519048038166572951,305893211316826052109545368,20528066698293033978479440065212313,154209028436700308670614851157288300442,20528066698296133391822370994401179,1383060415964981638101507690604346239627164,162184396411409803908037656135575023517,11419206705730752618904156228476586174057557918,20771693319790375024679627055869855,1344948127959670002509864687452363266469792,19797919763232816989060345003782049,304685908342177009932185506,307103759981406268281597859,20771693296818570590451874561798052,766340221563206821964687578399094002797180536627834789,8564488069162778962367662628944408532760932262,127620736111931769593753142673377603495,2367224278143627009402813296552,164844069446611613178221938290722385833,28272842531750402201811411519778356957015528787652680091589160755355725738,766340952447857187843148601554395549530737202696302507,170160494612300657682253632730604515244,1393953442635971234255861840186426110521261,152212184230415051307861966622298222510,1295922874538893641164783074424582957346735,162184964348595311136460916043357892528,10527215014066758554417494817388586562129768369,286549217611371267902943154,281711300255198967276515252,11419359170173439185727074709632427923242758069,170161711487544981027399942411187662774,10883809125953172968797675041132681910848335799,1393965405687982804007784278322925772222392,170160007824566649727988502188437548985,11419359166853046860616916119384226345487708090,20771713137711778094614534288322491,18580796889794299598726393346666428,170161711735163216163099988497472171965,18824344281917986357102609252233150,1393946130421413306309956414137721289715647,20771693327044077426245821416878018,766340949726839567986589109421859957105346780390141896,4799357614671138657677601958305361625058637233161249029923696095145929,288967659726609860668207051,2495919260851520703634592935884,281713514260855157166190542,20771653708121656076668190062555090,11419370059209180715185075594245106211826872275,11419370021325939416685538134304562629118963668,28272990760439198149354519641419021960407668304946036914070691650229678076,4708281313773874982682704980079961801375651278154097111039]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 692515624750670734317844080516460376811072865982879957351437303149688635937978693086235135172979892645410834203317809819142415809715801518845251700870172322045932621393538459780255734355723962268787660394792769923082682552303156574784921339169003508510275148728332996700434649326640976045365714565417022281063702998357134861720082956538603951982915779458032420724800949690646350581971172055053453135662883453841076975905008899162824947492063420243553786291222481004077163735401400189624556080842910366431090680364335959495802699023112224983055006663145444670829144919857177780536180545546347533071790618948783290054109782420455873595837175294765272783416089036719536063619895797071672539202577258709761480299916104438456938629418450850063542141824245726684916336341041102430715341072417475846214562440824184339583851913837843310009574473019315937839261902546336789722922391828896338580075002690167291402896539982051688997253143197733982856413560556360080214489491709859480304014304714947060092959451145951571415332023051202779794008772312841757074379718723790030410872048863513801132835278013160590854960581075568661095238659799438267122721917260653129027577603044261115325771775562096366451944957696123207567834876599704793451172728862273266447226754908717277249540973909520551967510359530020949647719808498530250671657838721924122919999902510786337938175847825964969790422008756609419934176141473560078353728489542895748449834934731219374898369054336704194219811276456826728424471275314379154749778306257602935574468289012188596144932071216110281380583267728349928735000120195669903263851342535574965795233892108441214578456545638219191926273865431217963598094450107775803110090129327163024666205248290140795929547285142228915555424159736711964832380444555937559034120394963149091359705245065406939908218775545679842559767110459816922307303258366199092211215381096207068402441208769824427367062621992179893449941708624507515839685763669003933882705259372465947236186288322537045981232548228885537161140353323539017220654116324697536903454905565505826294519178762924646784075804935298728433317648592878601883500641546287876449542805738759826373969066263679077928616953675290476281034288474691562691115738872690655133329861514355930959229674105111225133831145397949236271836140443357424469556056388520141636388292774197167552539835336020126667561871412060106293569911948967908528106465670264572959033214601429273401816757132873261772573245411397813444020051609732241497334928846987977351776195163307481255381177898731683213864579350194006928984742465120743864807721198750174052817239032077342091754054438693783581778956103502120756849748345222414060220696236315229803736537087475957266102404019620260701210025090908130970202498046612305018038900142792452001386095128212791877054688515142766764185591633795176335461814863243083131254415063510731777027634866324830319001365352240415980700158278027914276550084936501537436378324552135231773633157095383846331053425877335632129325125898958407562276531534162762683441678989707056733766865941021194138689138660058871384033785759662662701995752288628275107652824396605638691270646899334646611787322932792298453190322651369262436113122657528753649272758126117689341779420342454432889888526020232027715589575138759865161946837185078679344742590479174865092075282244866092715377986940260483793639529369842327570968667597464239001593023231357826398525556185043154188933356357203154678475386741509848029028493733596064303997284380755079760312808496019151849349291440016298449137329699545515169237183720930825234865586094690408300234670010062968382165264707113636671262526781616809639531243011100092691479334449840143391880988729308790486914790776529783078147931203011866008842843058236962624740311070352226824249737)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [162184964348604983133475834594697687103,1393964742534457083734110066594524107386945,1339504273648158446061820042954887212839010,57051008723788362417112314697237026778129953610519706127708273,1328616569487384284585354351132468401582317,232135010050949497161691374,483583020178617878438293743,18824344281914887105900260024660214,11151712112845908795969853706225105007651336440,1393964742534377853154334368766052330909946,305894244352561382026785019,4090267542404383338856537043196,19148862829529275228655988227715325,1393964742534377838641763864785923691950337,93547479214702095701487928396221968225037640970499,305893210848275765781344516,2786652447526473201006758010034212884632228257582335670599644355798650461457658126,6866154753122114958693518389641368381431110768610255646991,8564488069163022371098410001248934249107566864,154206026283515965592424922625614033177,1339513577595002690590849740588904322445599,168167707284120473705331660853925130528,168166003551806618102224556334434496801,162184964378319172034213272031303053604,162183098000440417124458964003361665322,295011108070923909943046443,166173459632335415518696378212869484845,297422760919493896913400111,170161874024156652276107761183595966777,1393964742047530683515466000536703764279611,2367219441554904835348055994690,28272990841080372289468515564396612665391168970978068391175033365423206727,10884026937243897254759699910645407101374083401,6204290328155997183238264823096943555669189660964150063444,10973213573183211160505449563749071470517563739,10214901110854714896392745583945726165740073316,1045427858075619887006622000937807256760677,939920938442209291912350044526231836372641509143621992,19959792755616648672322384505614697,1383071054008045698544621933253134452273516,93547211785430797153678070872747416010123334037900,10225384979066009498068350526623990544076619003926546395542,29856974740725743968921741038104983,499305107032317927720137115,165507466064113713293408894823446884766,3109858921414632362676747088291,231612341010570329393925182320409706502707640914092398921411514221638034829737,2505894113692605580498150896047,18905345133458388088000950013800881,168166327941598793898517308949661757877,10200865052604898397733976203745923807545127810081169519031,6277847101230150218811080882356676913297979286445550907856,2535602251323038775843405935057,1897360149190404311284336108771386323193810342026191075417361182337024700307124695,3451282951439435574732209024964237698463568517657785671671340776468989,6106198637265413008531003122853290616532319579100472685055]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6794850606623574386092568519361064160319782875100256060028246489786141896957033830765208857050161434346371721764297182036610269904136857263293961670862505076345555958025116232190958570508089926016623397367787742207294004963351073332010212022125984256584715586533279196753487760876699749474981814943694756836777435648181242101293946419481253250923520724958848537341852999481221618966380352699991008520857612042636498355537676969039257295800519573078789862068428925998489645345983366693331133649101946307530201639655465148470639300226548234612923180446970977673773626714279274184367753554524752380679834206915441833007071339204872616760945973356087881427790315125520140051090879652869876905300156353085554274865278139546692687143792059721432327788497335602268309703391063401870348971898207781171902978524503945039092456005809178777819396920249556732233038434985099372665187664858425805022342584782974380428741191807405848706334806443021094014011534729054547126340742927860103176837413505226657205180421763144527161075393914693027272203158228575244849632085779195493416776325806084532537296099027529911363997352706499393554919867505518463560114654401126881845504844927534170734470042612764232998621313955452086554943747547315332624343453608933787180062624647393819063812585305052554662875620942001407129351950040055961903699269032269166955855798138888988330780332436589366214511624607122006430910744847274273841329274499793122312547063219174595896914584115581577969123182910303843295656653222533056594747838431362821562646111381992807822277339887228422996470175196065512827157330613615590643735498203603381124792425262063291604672392131095416393908183516361344365462783852528428392011865864367753248938904817916183569208595218221594043462892390439077367008722161584043632245076312397393702840758630389530883073759398446637164464005036121297547298179389570487476808286957058518759477540931802249782499018323832265113470966096842503785692291376423645081782291907515504979198049858994468130099896615520230606079258297710358152928112462090507292400635183489246526593398409337570380986135833699200936114771647241471486233247857623882770856466052473585783597109014590493614565555288300719901674742648185591032287454165476275203392523872315030129613925521391644221155221140753616779115488891249305809945822001456998674074303937938982980383408523261320021581017799216330994699027218920257066877145598271262071946525933749719008987801617221458058971661564470644187714687404249443222763948931325811894012330291389355849845068674520261831532967693183754842501446823659995005685793312117420831768432662892355122536382367046274709978053612230116780347835598259463612390655381244986152172315237617585332408657647280723423998462417244533862866076973520672665745826136641078533147825383429315756978500447457069328560558115639457266302006869518059003195433915633056143184054752460292047848345056284804168481757708242426115266220021228151180974402309494837973320208010196300226607206329844705856482143246146466397002817828035993)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2505888071277351042759463088696,18580935525779334989997342729712234,93547211605759713334010256563970727966541412741898,232140471170096582067499787,92451130273292455971986576570855997440861612815117,20771693301656340156448225863152402,170159439808148143691330319044497650451,11419266597421172539294777071937665004403176215,886049991212628700261397582449151919788397014222517021,163511271310933197108482555917449048862,9168718792378057743943612610032415,1361291652891471547695091394976155716039456,232139437827973541248021281,11419359154224650595231343345338743225113916194,18662085013552287127045514213733155,37783490024808610640678,2476175087612057426159769203495,18662085013552139553101732441502505,2416744297862550051749718405932,1393964742047600019038588654174119393243950,28272963844927783426018463200808882794879395505579211260603840219454649149,6277775265501449106483976945206853289235015470032497947467,163513299551885099351813602089969398609,7700155614073945289470481284827811865605881010917202637650,2047266339970030251603022412074330854536022,1328614572156786438777295349407646345507671,10973213565207843185792327106091490842817606490,23041728536384761556603573106815836,430395450176852902573912927,231605383200915702565538609956603747400089410033999821752795648456026793751395,1328595298837625391610817869395761572098916,15578713044602007271285649785762673,85080896392756507735118851717140034418,158858324229139417008033416048947934067,709453825772210581321526049289696091668350364600939383,1393964740506008098660226650044201711973241,168167139396458611053819938841993163642,15577940469663661874506628298224507,1377626535569432921160978983993820818977664,92450951774758111403516540344946271665999631627137,20771693325834560806340703283065731,421287737822114271903676631790792371713824234288834934211534042062,51426725808363558581991776341649182125848469568912522952487899,2297893583640413864838887125981,6277676490278754709723769757633781345130733550348121584606,51427510455061044236957014633861225548351652864229334443799543,3451289535065412160246399653695495783393215705833397176842570610783231]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2149132502484931498481213990499721310675358630134583976346258470824274105818636004866317020329063424536259170291685167856225249308433495052901398231978133039362293577441055152760688158898332576702415109882154883854970663350813704936765919749266123031261114913478432045029026124933129058500428562058478649424836573057398822408703543751107249091692985553745572979013557491455344357856361910900857321695890241223510110296095776948363945138410417217604508003625048821855602244199603998614912324000678437838638016998926770180944872135787790268016672579770207996714786619981350725077198754180912020360204380089332221482962326609970378722869118646106112258155321360903644223927383861642839586239797730036695095461068497297050793552742650598647989533408974042847035900793629600425685191879459388732879360654091264043368311372945477370779711396473695750359418346108234141121670286639794664965097074738562172130888466790127841782411006455894370020561500458552080911734829074784434778198183669898622721764673202507421461421019768720704785406637598139197624379372757573896953216910360019541590130058216258553822920190472464775451453988092537502043154010496797779525097413812576777801454085727725976880903180616160451518257546333513109421543749342412868253253915904413291353521722712947301179901615192380769777547926202131007448725800643505776778844375716903822616913640674936131736367536340396905387849160395181266483350959366816574419722166023278963083088410572015090813261267964298120402579702006575198779345293773516073560932197231590107475362072638227236790831284178127425279505030532065206300971749664474896867398906472037944199302830156502358657574954792897797388113769690447826332064119982577371255713197064999890698476668248710224402652024758746530011321796681808884525427739194229593367243246569338802783218350259136963542792078241117239732137852699059441335085809338427239832868769964832553191018973792439544092808729222563179244484137761567207229994040974020182967427897238975901114012401585411251625963812085341423792078292669419893829437747832196227646476769061362864597810090386990825042070624534036506350231778298184732197392444791494614240592472420105957866103643636192892036279689788719102249829650716137550410156973316394897944877628498469998207604388222471629533050962684944121579640888984727908783540984062696311054472568520166486380010057453311052840181029986136095212587121078456504743562460033471132653505413827734725996137631627460738578532382089131799619346390479763055690879965143591770863033110845433075701832248357122767410043717162910615975096289524463628802520774721882753674263788871304502782506498891906799091618859568383769166584886631055901584756668612681023816046497045027744797035501828108344000878094969083365624837690126491339544909841668532382903531472614420836105504935565489448521004320873542836506943190203557110752264053071148419986490185521690219845355195469654423059703201845859130939127387464572380)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6277676490278754709707152621923225943169857610521718469650,1901697160481173695944120611868,51426725808363558582057121854536253625469368353243433486169117,315961383704545335605530320358093898681723222993201181715964507171,8544877127586385512613762754135136003228593406545687725172509504004006447585313083460275267155055,170161711675713079762330877443635688564,170160494651914740858261584528608867445,664272391084685109956017619599946867586168,92085041163880157050831204295202290942641503122558,33650320221073265669247,1045417887810797809463780047856024135578752,20041358196077470579637541043975298,33502422112677936673923,170160332353023828468890241152594228357,2476177507677936498795610748038,153544414438807850734162947627148129415,28272842525167781248148374339121028565627568565801865997306580443871589529,12549966924291669823797730059436730278007183792883085331007509549438340791536584824826369407890606,170161711527160271210748095380901082287,3451289531248885250307116880690923768451757488677795414882440866870456,1393964741073975022539742720002899054703803,20528284579369824915449679538304188,1393964742047600019039326523937067775308989,11419359156883836803064508859737858494280250558,421300192572835243716289667221035206540627861558324776244299609282,139587412267661287622159964683000001593496740639939,766317930942230799525853648875103459065315317104162165,162183666115892917673185833881987724666,3451189148238760115431265124143268375251495548843746686116030250399128,28272842465922385129609431313759349029855629530855240479388589784407389612,22888965197833442049818917497751012041680108133302679450145847813574030569080304580034,170161711437994736835721729355171247555,3090490889684826933581085393763790045543213587244435614130479761598137863362229718,127614163670260012813358139932288824791,15542774161993179537459647886134236973437657194162460268946339803856915591438292071921,142175107703724810260851093154185012372326890472783324562715767880717745676566698157385058332361831853818522949253049155793029921705298638335]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 521895476213720046913070158557144911810874995596735896037578283013115209907241490232808764105203083691303475483289386122958125713383983312408265748483318546058191603665957909098159111091790505572016086945293393259234801609106124424927100563098000190523868634487321565897957160189572990333214306646253271999846357451633694421416707288545300670803403813126993665742635102593960963250164577739977412173030855584596322452202616241789614778875824924542670871474347700241240533867241868530743920375334786345139805661006527768368545745340055455316999046595040917799269902191918598523589350459780539229528926091185944087187948609198642827689995354527575253236243013393404013466846753249142755486684579658713253523565171665627031445249741933331008987544245839023836001021861747409711204474421876971168342708001954779220488660902837098863765436237758968633040343887831942006415857430709115116383228533114342342993260284117701170132584383912945030088240222284010200403687741082218756089957528029815302997034368121757306737803725975385267578733625245363026682486241207786527880796220505125880363916170668836743860363451157008280656103364217322857536501962446983319216537722371658636695507994834320986565585193031338049703057178710232586424151526150328226908523769636706184976837147804246177988220840183583846733147990427968486248078134433876110039440999395895415816005021112212614487480129245544622889703771848779248427796643957047735708266041341700145670671736155626145141822204225326305688908930845344830943629007937471284992566238637298609993554759077419399666355607946807557585209852189284417653919411116533512116845798212328265272233883552468528879611973828161521437655971374497685491038117736141663123155554539440587948857016300160030481994306540478278820788991559955096997478681504124027545178022620442700836404316134209006532222963417677641053250943684762879990339411269422811051438902565043090530771689863608606002654763720359122705411066536370814935259900559249235053173894460200423942293464003654266977354306027380745189066744945129260110572312885658238771413861273414992745199911785651082186398974170281558377238174207184619349971723755128604637459787599709552330422695858235200595859029338009119960502210054258445289670394991222973779117323400500371123841550769520128288169401338940848661852686458883902734633306556424530590193179197143569890419015002813332658438557121460228855737706390137647848022315676842624715758928268493355093550012189409272155980304318531288590741253934629291503442489185942032790179710951238451564758617647346945368239692657679274153948826235237220896833870954352828324258308000829309888633213540477026537527590554962624038496136934512297770752325556974379585018661009631030155592595963939380466826843551685138182751477978171167535463220736476930246300520058913975541627549104494832510133497066541726871942994067749)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451281304328724852970410636055936253903329228258223513016754212845403,70000468027298959216592768564270943491257022637984735035587787942514077910076041060833940262949271426,573444107652847658960139606828397029577552687081418834996062111564986579945414029027834469008218230929407]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4941890213477066486339282911972088301907843868898759472656019547143289871644402613014088546273885753207240446875923458027048971626880669678269582360163021889844157975197769132396212545575922680991042453834450647297943167860510644846485986134311617698541911228747629197854617843111539876159266745768128622311177865290318922378245825471544915542981155582048561735717965001000544212860887219920843390016389032932690374074486681181952881709716310445193749937167054696006495449989124516295517656757024173534596148796973367022328818165754252613172795811125965610583307761482065989633143950947258874235045973685300164314099813508167788300006731288757012107812676126389921032964762123556354152027835299593074342483762837568285632888064749131673661641527330392722987909770679650477358635132978773081955303613494493238564959115603361479187010948366349803177267081764612357995912241535825272782529878712114997707572496525741422497764946564509992665501367508609589841536241880635085175047240099181289758751494235441946056516584754630119045169913171964527230948307453862951058946038330419103575577197758881970094593315013436530267067310879441271948552633765221347463000861961242265704437639856697897614929450120991220265839633790511235548442071289795705701405793881536838112707217139706080205817864225281370744522599572326940224308470874834991857328413707729852702441331061463518957585398586800224171803561534647397960547091806664730967916553993533958700939665103271877631620901210070100472590035321278905445635670972611873157867850161980351701000613937727949461521349720386238065750002396716778320225252627974633655313433419125670827999805713216737951254468252798622759342002340797985160145977436765853025871488828167985279572108691964031026931570029920242483419781262028100209466211037350046829044854694201590228520650855469211441803432670684578717609787234293053795095618752255110871702710435025431953681948192406425291108659168820393020707657507354316273144563924079368929268858857564919342408060188200506106776247616433063885620339855451239517274595593474753745620107422448412404930318073732581314950141158650743302788376463637598273528077600607770202903569981358695551575320980327231683575839092735130773941624433349665355099625575892295162598877402209707464962322507156459509048796085691615039991186686138085681628917511806191681586078963412229961341081273784108954835231631102606707887315291843973542364424595913119770206409914050929930703054716116495629638763590253967060130703707744042603196809495571772318057596137610817654235949423693415942872221350966863690811101020293927486295860438153937676564362692039974826955137148034129613365800808182130070757768457005604179735162041717811182312875408788)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93544669304471533145146767903950960893710572632093,10973213573848230895724080770894039241407346722,28272586346429047198531374669161804416760537136746238108047408055156914225,1897311299071433049006907986399997092395644526735552367392432321657301202771949648,6277841126976966040219415795470615401649079919734676175084,152214861855144632315549140829416864130,170161711556881717356112336488862071171,6277775275366942003061178832941265292892010113192795486596,1393964741398493582242798544817406621661620,6277775265501672130270843549987734127258748095047121418704,574741370284349764452091516808467356485499544274516434,3451289532052403318271095200718443850187883151528141706712977884756470,125837714887207788905658961368686495122311414830172219870432733086426748733235326749784575]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 28631647489105434824859718739122345219780361288126352797901042621630427667936060088459160610370119090165434594097679290666821179547382269066503598226993249362327042649804682348609154090055850362898991006560845700679284176456847523379853504526681201964497644787768222834394717767236004818169591098414718347613708804080299528934311607929149164231391373894762055111138920207892740039277089653460562486621307005586777975887511815178998561704709424197272650090696558706869025632684137132137803273389628779579852315728103370336129089935004173252134176996032315647297566396561579718251884486646072792541956840050029526126083193350806918269142990134664635116588477000150535639504545131616355061751401306840114642071448735443733135525545387243932976099612430630673841218078623692336605456372039081095014013965603647901070353058960326122358895526220307660150336834907086646023743916756517177317096859666268011832120598508578206169748525334724779891325186551376225009373448601321282170938571805521181854446765843255100713053633331118347536783633519799789416910963373421486767024258395106891772017450569665559401234438817686176402389798165148281598514897401136961561790659707831190373093517161008801611469348108872306063228912318414871905077061277149539464180338156133143387372590999097152622554075048867716559756091626632038895450413506801914260868012616876381536232184093082212296696527165621858444444458142463482548968392774454770101507500344971326267406891277104465070002488962106554606886196606038986546611189345759445366740741051289784771673624436089979352438045667886763958955661615832936525655318248805890930128976422780653470193899506534250936994136858297465334691965124217139919517392061886533718614386776952344115267609609647295149764264418721520087814856290451705118622005214664642344348333824361984102269143405758276911277397015972745363064132778919330311741857025633153322400630592346097003023425047170400066752248051957877945584468348570291055889746292203207937901430929882121206872092386708069943126709465266658863690140001599312341882114433063724157043822721014198513433483126670648536385985410279914394551954175305568157642130803557747082335997627320972600792824444036289755714618630613786132451352160969534101457935862592605160020321254283325010033304896727219669712151796938715560688428196281697122310256681715757449231463530187994014754320477257425604771940039578360828678191005974409338599293795306409392406347547538637231395577397730948311311901665033530793918993164892771846636465636476417427309655299188297903636830516291142368285705284179402645157075854294663888796401555182710431531735751765492371575162677812514548566098006042496226675393179458411669043265707284819950624044635371426635538970028485369867459793715907041587570367184476)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [19960258221071272311305365153856115,6277775265501672130270843549987776440695452275195971025569,766339853600611569809400456658231286939677610377919205,6277796229646667234881768578272554357434716089486955953097,51428221631777094196680646933092841331157409023344060037774309,114838874033590283081790552295556195304860716018037108003463838659702688495122866160094768221563272182,209388625754767056189205194958853671082660402682771833685155423738393445228258755015654399]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 13151363944174029692390179370788299064150724244280010157421977808820263432568820784884503496297856873923179575580074428916323949097533416140261091497542370571673645488833118298859959366040008073685782598809824977482320676117298835595951888016276165035502253558722052142319536343477882430370734013431212675876855109089204522497233396869187565360283533854706907153098794447314170073462445387278451943498568617643800820442277378251989648481254820319997610805328046563204989735206079094109787296867273546845594911476534570364092702168027084946271534317427167326646428895585529122909685262507170381726000094675048057876126893383055163471201170617003654090453937608438479872822920746489250914190960343864616510194349871750604328333554467945766101933101959809396283163838886992669696093864592000126915214869778881145824703351241744736304807139996074307874148032411451525334779587827580038636920564196690271116718944420341344871687686364183657623262262240246297051458370537609975826464201614638099808362680354991973285151369635034128479825390009674506030973678840507494379734873289808743670951923691096833053009770088541219159611458456005424612932437583931744057677629786894534342321563372576947866129222842113960329391142298165190627804123597881266909138134539989795375397545727341097901087726270732315835840770610667461676266065640974940161435856462587830748038771289811254091099701327094127680759651428129603319944665701166460382837341190852710411427177281158441732960212239200080677849929052622066812980417336088072096820506814885549817317926902212935448708088726710480933862376482771989604365641639730103870410344000034825454900176329312495803864193176071906555963020400925819833235657198185627743970023446198296595731960876410296003977997393354641056466169555862719030219085203476518197867771907765016125912908826285060390386473328512148119993764191209878338601395381443397823496251092544696211143288736799419363797309872866525530776718438242799326449445694016593723299441315815214371717436463051429346626008347612228275345845704027770681062680762202605841563089017908966790239506760899036934000149941657993527751662895692074031846467039646757911277309921120718138995794588747687790928053575092451604580883093663585740228544297351802364637365235509485835660675868602853765561088481744148552025166502232060864765339256292621840491076378557040559997225258159848471973123440974486712253880998770933309603623647559650681361190479000562816847206500692369460509271796801630548975645591756369737272975731174510924407452229779221468161593517139108404368498818789092401996659014890780989353116913669201066684124270050538126987643036064142792185320307414313637266534575455721174316645827389380343022751735826497453311397498506033719279768945)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766329988464559586214702581785612075342773419273796812,467374119384181164643076469924328230992822208213539465721622707419,3451251685447339647436140943057791881165856687517618485243094686940542,766317930942230799525042322765889191989902689700855213,127620005004225864494206069349902597550,42187706804504834167109064940757721863537337980829249230073176562498190779,42187706876900606495523775028679601657023136017257340745941400630437264834,421295974335886277854283771545228405254282265820863815343387098607,1897365581141388335984241631720293657870348460434703803250428356132247372620021234,78160043498364922131086467912416436292672113371011253046737948380643508198339106646583328148511124273149195609511388295148599444442796885005059448520191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 324865540841268010367113937328240962004380408377099870098657445124752473940230148366321963705720438927804130937807973517730221019259516994653348602339189150837401455571233804909240024727126724786976667755767163904636760944108079559951284238735888971462178274528060591656906889499578501178991440143090481475266979631010876423165625154690806881108052960542849910712445515628125628871061208782089571017787131521991185304343318086933929724738251782474676062015382717857908615395242433615011282466717779808493934351846969561958719080353091267450412836127633904068809593481719621817325774934513944362786536230953041107546425713770927551979711779318933820998021661812440178434329800218239236860753563802674767436948080560853371285960923465605951314096669726096466759235226994788499354318083077968187968089153660175106712681505739337708104977905444848693522099155328819273103533663771113165739805525546419707073988194622262103877334875586557931198993344971346015655624932910226732007092088550245545652837122371476457631582938562149379042652128524108296127892171573238382839604934909118021118498300866045009493602856137547330373682662870906529907604357302068989507124084584709519160396007887054763035368067187182992925079371874967958636394958557579156459435526221188884094557825807952674764016220669542133787416577118074500470450267221315088007278925295123570309859548310149931209033287501466000860818917606773191200182537219063076015618530883028558990975058350998124132943315911859658245484409010710492846824362622324087209415459125092756559661610332000153893300395156756023587554804468562594404231961918421988233299769934651667740463478934672551659946291889528945595847943437893017683703247998150164329473785298246462694359801307661624128467029797640734040164810181952844570427861697558279779361195842113457326307398809986779243039127546065759008941701208239961875551204814948611676586155519722032450032646612077565323589540717092747054251190112210255682753029657857573511164647084563083543098248777961687582842026666023688493009900322178720223203631321715844917513410914115662166505505111757623879095255947974480425004098658068299280712072443340565837802166923962959757526201182423358983433706086749464271722916525601082993732578434615494004988123905874464481330363266355868257821246722907761820908795194893633500865932104938288556441527046093550162653988118620157781412051595401326000021795176543161315584689320011634317790117070670995948418753143352130028665005123911445569429641683972381665818307582095881843772314446706106419737194666360850784488293519254145392724407180691543459780864143579003999928517374348969673286547383483789792858667294858447187734120525342816054001045388496146666992740963470357905144290036975679439741)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4233132923319686291100156753084116365770752243704991663732124602515150,86238945395231561141727832781290027765652977762002,6277676490278754709709146707781241939317668573223068811147,6277676490278754709709146707781193580513924497186902425596,4745366975490475431234571630956175071280878509511784009223335689863167]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7366550795695657231300475200787842175305763493539830384135713938576846405695708362900277333339695074477539344321238610354213594777653493867358360755931349291038074684741269955086998246555003400812442468555366296013409506251151532944423704952268585563850429714134966998619847492804003306881841511436873916257460355156443115262242951774580307287827420344659463559657175640557851062307319422607114908884581296259496013571397018719538901458231759741894613157907972965831557874304530867651337396394393922686340192420728449451108176972599514546056158083112775676990029759283243725135137030401305727611375676942202153857016644650032850647896418019696343566010319212705364639507947462792879312189572521591609110249254058154057461421724049511179459937165201243087992263055501488840109309715111425018774375860598106625662642169983612851943341242945568904724143730927552367611582505929189239939960790148857022819179445759887776367927231405252833001349996211369906155761021122994801531770185277933035950792689099880068518071003871398492819117979641726216031875242101736785947648687264699772908550197658323128050505415448398467874483451062936890595663027608865638904308482719432870015926936534826048890383876294672683213837464418999115493926804461173203588100536313430714915376919807850893539626798114733788658605483891101232795937930048924743967468534364819183157661360815031408991639847874386154972159188291184671746770082201441639833256507640420680564329880765189146131527930801475236192114709172507684300908192253088128849215833751197328487050145771857725822315633762026030417915510844690722803413963703766749812442271318941495117036732928876719305195794845603317244172772687781534028013802097400318516943343660180303786604657523970640982780435082745963301770017813507115995019838280342003125253643896053089073115251520592562053603062484026808846016476966934751190289203196405293239561637865767906880922155058798488682135642334246988364833620477629777127363863712324616107012610224416485700794625354669973999706922921549786311043648893184121541304128459393965252397381466830283016484593047715153690471198658634476631934011804238872027593816704675626076061059631156977705456065570645161521741147046990073527422168738101081609133099488103720892996311279872967576595738474321748656804635870172158377182352394690975326668816317499898265225661266823500183071197487934372918119531644172421893084461383967696396302915290546176501713289928031915454445351405476454942398509605057191602008688040404031136350520937003781801503519694329027452095888091826614747691514681207423161355394409571993228822494929388561391250073605356330055099526317377779527428791295946083036779257802087514534328443697880238401058490)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [766317930942230799525042322727196481996328673435631876,3451248387005499014220101536269358878671041387052100951579476116685128,766317930942230800191603461705365741487007303639941596,51426725808363558581975445446736674476118924678193030655558117,173312846709652164203325373370933497865023773511963293898177453227779318700289077462072111830260989244353740280299410565039571455]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 23856598382938569476590164985797860768373767220285638578596097791019643008465362351421690433293473044480244849543670975410467219846197628863648373644457073252985584888260365366327143694172776628753880646253947335995342839977440625052428154244472143918238620482851711668164624494564608062054152335006623096044669226291584027170410745752690221047669081468804835072667180689864751146300752483117069509084355634932043972005135802392626464427371989410096995118588504804865651949032897047617898089998622547106487013155038609394246617210689017046049865191564563228823412873840530518159355684492640826707092028358869207534758064798900435920927210984577619349935117364940428775058116929910906074438370172579331552637725548437780934525791422850955180326334915874418276070068713354784713406866425090846730115738021808427172193235674150059574304747393804689269166560797142571282453843307820031881286360230424413755028789477144920406004707806831165612670646027191894908545273412710520019945683377786009539233703346855241170863361468839305407034665026986887982912892785110417412326230793780384956274082765021249535869499539442720938185979657575776434426092104868775759255300071407632944909396591515982739246032755050679425903354019658334695835789874763186610419914736214820889396482874685936812147248220172588776717368310246331602699749140831263589590237460080476225035481653166458759699238483715243462929280650651814992895931197451885576810812403959086256683722672634369097209552144318300290982032549466361238297890785686347928973483266862822086734252549979148654872680572040544897889268109516343896626068282951884566985849019945434630656339022960074492808687242474379294992303504492974220421573933231401177724931685493640569006897360213531943371040129314197825064920990434375825462511184497729139723110787610336395212933114223661792045872728652478812541434067663284076702924186285625668649045196434827055471340565022213486475326759125218960593516847477280515018639987816452470808952956741414020208807026815193506980981167401203140125572382406288363699515869790285409815506953450192915290261727347654593887146617044103069237164760827129443738940339990813202694895591462170648586457384512312776492801848382790069431315794138940191042450258537715027928937841767246356410574016916675388688290974169405292520129714117627401116218612605761549218549323627297809714228204976536280841676861689089711127521699881242384211119220662934079666985605145017019218922633455844908308986469443346478609299110304614534753360289928787421726919350697537703475569371331310912566357308941688650594813464787607781559673313520315504636384433778462293815955231621152618005649381917480115629822621788943915214735478875520810308)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93544669304471533145146767911034726806191659205452,93544669304471533145146767909411413327705218663271,12667868743822243235963073516538782423766582122,3451189148238760115434188395239249972242932065777868395549048454431614,255229746765065263237259996353577465575192107009170294912866950746295733489936367569752322208647447772960253337011535951734686719]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 23494474888364208740025377463358567309605085701588874002210567645785135433545959191594864833199852422538462059706751373497800577925919853761461891208051191451465775914429531425344762828471497438240929273209290411040502870769811654091821771969278630011904982477857455061917040489311577076076699526278668648667290480415850572006577956633812541502037291132011353059937743470683180426213684304786470757343620418753453826248890027925555255248043776416007982246253656805771798034643310411825906187413376065449234782989824004908630457051130424540716286540335083899055430731718397734871737959009571218223121407919954016743671923876014522931032226740839040264004902027641758958460053294106353068161639954843991168730610353336662663698512478265136595364910557826999171252847080541776172532462697042465602842874620531947177220780523373385691646243930244559518683782491000361200428401742742732201941850378260177634357353447311091409509681890739044143786536460744033422670453198776723542705735952141279319547179967407620855640063931651338922514271913771275677875101139704206765783480466078326058516780691715363114311033606986601708584406182800944987730947333042739767791143239627435351456134644367673578741318447643195604991808398751962878384659048924572731653645204557361517765451592121527235702654966220963926801945071058257160421058108734997507517202310829642480334857666844283892646288345121696813653078850994304268544939340848710399281029228601950561996912784830354102759758292841263007148918702553681239467310917796960133531728859952898821229570006296617721044984872085221722797065982270333370037452267757198808647953273176630574120934581673652869201784459301267284603892881732375281777659234997505086574573069210316447362657165824771567479715040181786451888728832266681292205234727505577848722507783309339453800568835257203394287568096138753102770778465577247381130730868902812223973521977213229114549252118158853745971014341219458819461693574590534144334278657368466598304242152294294792521219230604862601191677713155231868699185143657576425046264219079345261317226587169123326305242627448403782584880122608013442832042746727362491260541222693623688197101737576335666960876498681495644960877878792622647733641573101573336905497900915071011520958502815880657457160213502505725272456456532655472944068860020535005303339446944876504586294239090392671064033286150292713183249937888143340771619304236658151485184179551669388384077616189437285283425282659657624527929604716271661644746408974529525729237632952191288736482287951735658770258199232989451922506327816439776405942491832520308530894807790849323436179253867623182609694948002440750045319458076423444631005738683913657772643453309348917322610036808)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [137392572936119580308844756449147004111438629225576,93544669304471533145146767915904667241650980832766,152212184230415051602919791024016475647]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 9596510111285322945271477727500941916028578910838117924964801848422577575891226751728572076420990876469044576982499872639694396093361641859211567901641425016544982816116977276196735414299041598456060114914070942070551356132483589097481234583250395287651814923456748839984371246051970702152753612108145633253266443686064711845015851871260707251412182564840856207096668322842891244850167098078304993852907767148530286278405500296032761129028572408165662379485195182128622344672783262726353876727283104398274740626875169903309596467040464154394824815585353763078186241690774425281756225897244941102925498007767781025873025477313693410646024475478602038654362796010460126936735777611197468451842498334990210202787254297511110988381349740766790815995894190327619049702983170901540210572774151132348981783942852027477486103400315303627972398485330314082698681515493883979395942069825358669626485822844816323609419868575619738695364046549493277437990257138427894518342711773718040882248672799630360007980204445961731068719486302432094406746640537438974935194461921356525517913871093268739178542934129204692339309856536578032403693887457957937431081326483700910802253524202215339596287683738498414773442109256530593292355710564673015768898572198498199199436301353286209987893501851839707910374004956854000341816271457946783015916526980376540287073357167481894123237253176346755989164039052981260533422714036999275151199753501258611245563198994778451970491993702107383361537863413833673629612254532329973740448124689024675364603546397176208365986575361698578723088176487893440520285830650273680698449065900888411455693787142506527972078316037318809556316203565334385796091792857765177746427559228593226496799317047651975061688666391058031832988806540519021492836917688521484340633534689708660993922625873814936195939617115818914536960813407986146714673120888000840874082585569378832186878105195736243925143117289259487880312853755895705545287582982954833311096147103667435074862264623444013114562003120581181251465632761389074279054824588218112990842256105656452807816046953595871838693427478243630693969210812402594186867793925058693199116871886840409467100893937830458580573120269845988071892876722906799947698981432510087136755769061614210651320803582674619778337900001810549632910076992141840844939691506663741669263582531020099749676981636378202317962161871138109262015542163807977176026733798461379845338174813039451975996231434504246680257717912425907333021047180962534509261358399379132101716776141650323596509263210985711522534975554776582588759417889412079734493009651184505735162221858125422692981547891470672586685657986414028771808698812709706610811376732054499152774780444788316)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11419027014705997698378541726279126665095202375,1361283676712061783007394327969698007762509,17282514680680630194502649159632462,1393948789769999283937669609310535412631121,1125496570611628649616803786381251746507487760875538009,10225875882120221756384094503220609200021949725280440338018,11419027014705997698378533461921593463912973924,93545828959557404435375451126144759449808997893735,93544669304471533145295320720323764969459522913896,93544669304471533145117056146183572453013903558249,766317930942230799525204582052394534276694170754008682,766329623089150253488973050671450427796206490733168235,6277772283674250161570163801809770891430428468592363095660,93544669304471533145117042847556834834323952551533,93544669304471533145117056146921442215962285622894,93545962764028595619114300340454395339978033776239,6277772283674383966041354985548620105740064358761398978160,6277772283674250041788776560227095932015317370118838601329,6277769279190965622892490344266177150443819354898184455794,6277751320258846100758762875922588924268515584959287576179,93546096568499786802853149541334585356308018284148,51427510455061044236957014628344410139786356613423479336519286,421290951771771556408600850739798559765116798682978935948243289719,2193796945661792946531745758861579202829932493679747357651564771158122880085968504,766329624471916239179198868591688771865277127633847929,15543226249594271397954577272275673921035955860269734326375121231129098146381332137596,51426725808363558581991775012096667787274169938322306651571837,6277676490278754709715792847879019642785960648776382072446,28272411106775710719375710528157301400336152760836895907649585091317778110,11151712102876374249615460263122444918536029891,1045427858075619887006621982903616464242372,499300237091882475914708677,18580588894105411480225201791190729,10421496534985798134933612197788371383132596281660163638990,766329259007336592766571235196830203666242217375090385,4197737527589914322,37783490024808343324371,33797732176027418019540,33208084954391314745045,32765309057825340245718,20771524907955908298270913392035543,513809708398765021358114520,19797899952563492664939552536807129,16227829388544741314287502966671066,19148892559435539948810677101020891,20528284580581112512842469952472796,302267762167716857762137821,17850630133181178921372527785690846,2971192717808579287289848710879,170161711527160274753099468872636974816,3644650234838746474654217848545,170161711596495797875753106288265938658,34156845569443243731684073558132451,10142274488417794503300339668141796,1045469069985556141270124197188980795524837,34156845569445014745286324091766502,1328589981033136986716290551832981931050727,31364986588964560610218960804954475618251775166052529032992028675176548073,479956242719760796774647530,37045295905904797959915,36454928037952054380268,36454225456618975282925,37045007675528646248174,37340732041460302497519,36454639807575902668528,232141947287973219868362481,269622780343197370922583794,288967363929986208823789299,288967363930093964721407732,288967954225904323427059445,272041222350294582015575798,272041222278236987977647863,288961608239590436782491384,288967954225796567529441017,20771663611646397776527830770796282,20771663611648759500205618924373755,20771663611648758959769265593403132,6277769288691841335474383186340820198884383291154793154301,6277772283674071635827188315241963642727361321074556847870,766317931031450115868566303655477657317486367859459839,6277832142395650548493726138288390887408473150772470531842,34092880057020468807427,20284776819461282529396494010697479,2268180606174235228270086080264,1339503610007716206116387724041663130126089,71786750255111090230605420697815926538,18580588894105411372123428577363723,51427633054704313508065699918678107278155203438051806151624469,20771663611646397776387089255909142,1045473058318659846005991547492280841979672,259946060457370807347824409,766317930942230799524798022628845644880477003698849562,93544669304471533145116946121094837458277585766171,766317930942230799524798646589315793522470333323331356,766317930942230799524798646551834960953672325420467997,766317930942230799524798646591734235457509950378395422,93544669304471533145116986016384754503989806941983,470665730119673291614903107166468813646044447146406029226192357152,470665730119673291614903107166468813646044447146406029226192619297,93544669304471533145116946120061693662972005107490,93544669304471533145116946120061693662972005369636,766317930942230799524798022628844611736677295776843557,93544669304471533145116946120061693654175375279911,766317930942230799524798022615545394415000277171685160,766317930942230799524798250411020766066253709223642921,63078595913655647069731719274497536587714640761581888322062122,57052578247684433536449361425784287672190368481370353495852843,628634167622509071661780148714576449774618038409320801032932869932,93544669304471533145117022284159541116645036443437,3451189148238760115430166856733369027663713841426361928094279585842990,63078595913655647069731719274497536585296789176400223547606831,467374721005030879530593168803349658371979770066328852501644494640,2794063134501152593972035753658722284675257040597208006621154017878348749874218801,3451189148238760115430167704477509153435174986825220332546175036999474,470665730119673291614903107146530231420283318896582353153702709043,4233132914480472562034624465278433851037706620848642004904250706937652,82964454211360651729563500164217627168958644984240766785799989,679644808899466458968584193345270801768109219710900354912323487542,470665730119673291614903107165806390168208314510374004595557615415,76737569289857064411838397059803631444197455433000083558156088,3451189148238760115430166945936351151095401161586838903506494542104377,472311234676994497657058076371628151593228593396188744531020007226,63078595913655647069731719274903184777369822530820579076785979,7700023915241167855191860263049705172871077100032449496892,63078595913655647069731719269791977941958385524462322033968957,63078595913655647069731719274903184777369822530820575586797374,3451189148238760115430166366269423819070044887018374796113305741707071,939944325590962872948225129690646648853642532203972416,63078595913655647069731719274254147672470968416552298595927873,467374721005030879530593168798032746388840106574713624260522854210,3451189148238760115430167704472061311926216192614253885286061133580099,628634167622509071661780148714576449814204314372655876554215049028,51426725808363558581920977003456045916779263637856298527016773,51426725808363558581920935127824735944032407451265010393204550,272320606988628737723606748366500593339805396258310533522637071068742862948167,579269030902872890397131073237853500468561879386062754056047085385,51426725808363558581920967697804904844437204374276192422774602,10127496851972735806831481954055827564557428415667809208139,28272141502371922865603934200678171764998961072898231296579848855777888077,57052578247684433536449361423512618174036610218505359915009870,3828733714473212965114619238886041062219873415122091903174642363844431,28272141502371922865603934200410535593379152592177198963435691996084455248,421287737822114271903096632723273915050352915716810461632252397397,340178136221230596750750716438204822632550925424702413924882339611648979814233,163510622254010376702751543454636984155,20771663593512510482167651903752029,11419206701740796407415430149540552849136994144,1246935506144574869874845332417911430596458,166172080269999442709296154813495527280,166173297392877715749373352952719230833,298638623057210979913844594,142249988387360972835976782613658093541494793664249943345419201358796929474396782753630070,20771623972177255710594052300752760,28272842465922586070433730211916970362063656600684802300581070537642395517,232141652194069454333069182,170159439808146934765636822800833464192,28272923400070666426292638088228988546740149200916086956561690378443343748,3451261557671386257893989746284023070325831063257449599004618022373298,51426725808363558581991775009987178287011488643032721123755964,3451189148238760115430167213746760635371898585769908795514215719552972,20771623984266956628457371830601678,421295974262326491892721106350673888068650960178202874000710617062,3451243456317051029807338925700278986083767526812098784143152641787886,421296375996837556640289991841196973359301590728951319698919442418,170160007596745785438565926647235626996,766332547564453790086875123896170645458670212060563451,11419348279147506942012629793255287791237384191]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 248808839943215153437822313729998464803590628788543207461680562287683300383341534051714099380713525993153348003788023463750848453543927188928649004285906037803722706942519348866524845576897869259887439298928262510738270156893356803610740877164227574686662712557884939411218294437303052551281632605730390914905374594471101580220173687210765928131461093429176870692271203122240364538635230294653656562976601705438868071448144164303818729462508300885059420751873441722487347895277225472378476843082832281569530492413770923308940225282043677173677507082402466135964622712917763628569106632616158735349317681560665986906785895494092766022034585462805395012529180996585525060064608944530225579220520603791192413080740676876224019833168793396366607538420302351604566240853690708501699591207435449794333210985606554338764203893286085051513955835412068595390325954350832468169287238928573255901504886164006239394752751546130953327093501715660506742939537159109995880052818998977789163069143644422164308919917557072524872313555516248318497761782648934650837222277341531401703212953135500141251453702878376377174890882326568843807237522854702708307739643985713274674952795895796064557790533150790193122065195998150482717936458426055895641463632885279431750706660115508426822272270207345719129203052294766409358210161307728063362233346385953550767927211342682028348906543107641640074679493440376661989353019129478452536888602642007541265153997361777396490433379191982151109118776496177759662185516570739046767821177838566012376765572970157215676513954294011766675509658913859836787902291095824452657505847058153779128609030616391372819662309188609516617923007878852706617027574828865601244464314022296381118188405751227007268943598501654304634697789740334294192895920002173267186694498472882151719221249241213961021609584892501271012766132256305029395355944570896515481144511168373365853698976272343357918753367454393107797834041489001929879536717792435185219122715742182236820895082521652655694610201378810763644839321930379104643172094018877250778054924792794964177959654888932805531490530584568786760958737743944418551048566031817311813277552278359320729615717604504086250485031464669745029338586345794273086325532887734183313587394032292778078037537543870250549429995844765474950546185062803854574202903204358770533939085150770438536446258025618946212665413400983281762734080596116632550353362269516365685399034589182316021588986930873727057918777747847378234236940790487618871105926943035607490450085597408239227998570802666968106757879470717851909473963474825651700738176858838251596912063503049009354429751408683116765704357557910770604352988151785024729127651399525764054174024497283364398047555100252817623181078108742526248294209465448622956997907863702911841854840176898538860684917359102824543343373881443936589667891104847881657681747419892853934509240794201199800392436049835461005987100158011901737506002429506808756497550081369051250416186883326945525318080808893357238548344455583323394541870990681989433816968235990824904004890827686918844634489490698549809453108562739871408322227228775341087027615635089124661951163881793221312869818403511378082278823144210482967153624900213371243625704535126653110738869172324918127484562798659710612944064484626224768683026759438798508039488585379790239018303734098538878507746834297807122942531715583777724219701127765181215257190119790888216054647932993066944326619420840113233987573293776424150664592041050969012459508391401500016941285365685134)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421294366515115606762936377406583894448806799841644429050754418732,3451243456518580332393929093999603843964263664083880324072429241288812,34788252776972680248786608849259356874010099046759853631355800641616365757,766317930942230799526259267245386995432420304109881534,51428197013063352155165575788922933093530407515702342185699527,276870726784103423131928776,93547390294838224455771427725666297701582329891060,51426725808363558582057109226626647320028860843340725945813432,38482705521642585039122325301547547650127815951758205604215197708756677356051540854217977357960498721023016454634,25949029336454134950864485625760323805458941194146012939862331069877108379881414700470671504691951436145794850443478528838143]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 33776158025721828822084552658475522632812793959763721035810155589639734872609081555860954764123983965057770491094340522018595676893274220493291680406429421670657972627171430003243367530958212271097130644372202288419979907039084994914353766452196869178012795299054877417522577686144972483813585283669930354542167357963367190060314876097207791188713687196834070508790623000049631786996574585727419165889124067068968073236022215973404665917925841404210463366076012776782099815028660400540901583861816491272973368497499565877917373186982946577497969073663448377830356734918034623379737910021629902735878886942083951362447003311964744317268375014809162131599273420146639352739315335226951583583902108789472193743131664386298248090480791132988046199993680258059235167234665767527736582238617466386246547819808459259915322661214458501865404951148866223326092351649497033925208412659464764719665056046378234074497999174488457595292216100299707615320707955412086778112621777558018406631765659439983331408708312415898504126241158720205747107564402454636639192491683361436979144277032867378946381318656044480095908864364882848540989238797475718237462908402843835105906133278665831815934755569070558384457770541548785033812696823424066058771927206939056665533117892357673894639674572717882697991350956143885769621998487771879152051622122283421659917606907312070928268868201417230390454283201340625997121278342821746739834162922883028636548833302726693336476590520487152918314238138769834188241907196189237404580841032630844710491779308345867271424822555922496031494369801644246021590499752741129780741310992544176561721046960967786807470504322006514892291088869810687788726605419879756694743709212711776559359038095275860760699941518864751848239714692718876751644841238598783334722810276068163224939402341343571105800261097367625856895149114970862508812915637379243959681299155772792457753923941385793734341661628523407605078433313213540876274917291291419791312359006907626618491958577496762620524908673899316847009867716959714218825271214257033633432858865302744032286644049835579261073141722102688766444560606125784996427642546688185843452904908143481024813497332641626239771729994717352885648225860597610435804094490765876078819182974959145104974848764560962387087319232487040076043812037491652787375279023088268222430670733744073463619954002181424971730742414939319998007238698798731134097815597804078715001799925642015840881876437950990223588260535278175408608362373870351319623952473547127138093775155638749011284952703467032218642883485717715660177253132205371864907206406104815535572018092480437616160452319982041572632113339765510270963771382521334352066540162964723036208904149732796956183000144141785176100446425140918832587522784278002956291924770979929699497647130430722302054984709244931152009699017)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [57052578247684433536449361425784287673399294300978384795650649,1393964742534219348466369610934171840465527,13381824739668765344181321433444636886675278457,20771663601970563838870535146588995,766317930942230799526827174772320928262821992960281419,232141652194069454333070156,297423793973223812922395475,51426725808363558582057121854536164569956688077251910789155799,231612119723268836811356505631902805481171088360253070513548441345857466321891,15543011306906145976836474085884456826010765572223251046035437847059546210033233054719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 31396129003296728703036782513998328433783892612726744687909874451619617248681482961379626963170021083987290938172329001911987955035616448771838954415374310689851719576271349907479161200144559522091797514634991254747656604683073649472119497459061088260781581064463342236469327283829361335192466241202823255028871249741633308576534793244479703174888164045994989281309212294640013166676884879933093316665417185212567238930122798716423504732205145997174307234669533161966733306994144407196683926927041725965759718344036427018486722014764172437453788308019038325645320956903783567392872237253068240030667789713666616482774363971062570107120979870912562085967095525720631260267172697966992483067158288166137363018014588129823821982903262413329954134852711037008151523073547247613010986031218901221377511187361486372562750778809678477421501949078496931276547313597156124505947019930351302275232614507668086029886591450463831466545730602912864562149791477896652028231361866522074033294666556209959146517049354647938938365991648806539659905341318768357380109126539920796663126976344655927434626775021367470180915683043395626826856852265970913321071030381249835025147726432667842328904831473625751406897936436531305532877738552516830212153986427542537951028250067644380266567619507742628173576414721702708247552727405637058626914258814577845041292244052553470842790771404850553728501003360929467060310871348556891557912556072647200690262935122817255404969476806425288539357516692486565653527575382437935056537885389721708821736889292918266929118126340735760447083408366451467559040819465664492525756671293661568148205604126381610937379703747359362024536598593790095952120482960094608838353594812686320968718864071253607711054384661350089345739420620779932782729665672042720398092369710984450398741961824758272597066332288227276432561590816671774925647778884862965215712771341565314412658304367143934781057153319083534404219368071174796225597139713765366232146007658404546934956311851426798104698405252292793447297249932438193590638640633775697713536138505024936294311209416627028234707722311953788338753954238327019897648469800290561156659129398168252884615097774988775974770124548808892341649137133896471807821834714016604799468209364409543808689408263956960854924834345919371367041985513587212384864359875382040564340474503392025266302865722937150441384352280202637005003821975533719661003427280455132940539247163245086069554959986882959010867218885784910278176072912316729065699739068567042610908701785542364955209410026097356242117695816035758700459500976915696671819202964663140495960713918548716581236749614898650318959496656455900949950074570771337672223932253199478791929626424734398365098149942838384562227847328621908614179172160019765341277346868969249998951867695341975230028033238416301293)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [57052578247684433536449361423512618174036610218505361256795139,11151619543413142108054742336662523262204398973,163514841440921965260697907628930518398,93544669304471533145364645357948953734573905071603,2495919260851520703634592943604,340167534559203073101034461076996022455371129836435611140707089966771425168895]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 285664286039708812312378880573607151525396918162766034190365369901794496085750781943771632246578653916609303968594071591341584306101239246226884839281938781011879901130171836532936697729911329729200953075254899465035707031366331344225011270564186385355087323416694300177190821318302727425269851280004093446759733699749007776293233165258268513196872592441359786116230024144197231178346324715921001013646931693662526390281161098498898692199244841619262543753861984397740940042913089011596465399238078042305204517820034350812374659193221138785023617445012377663213831930511912537774875630929656791456061144141752151081674048800038301508591804072160603115880950852940805810412240161148543488253692758142863518985143728547117850536753542768973959373027300421650811046878749134794446262147604788388191055166145428016123238389287228540903466519713966613578422318839002210589212215379183536352270803912074063071994036741627078202231814255060418645271695524824842200261938935081217755769016749552006472604282361803790683530346192860279063094770533751907122757701239625071655796267536892150701089455628670927393732377600638654166419895996744811926030628788697411507033654129527713694324656906447788651308407876514484565247253057964451316596804324037877114561483739795924675218540235955408588094065861306969073734767775892774467407013664931948658403020566797307759939803367060123884231338426263820406311644298722799508328233413968211238544962499234750733651878405157850689520646564898106733830657948545032852867945508591506137759001851588716985956279380546717976203576483851114912347019532217861061933330516443675586189834280832528710485354017786950316064068214833930429734829834489786790163256622471880680139960696727438671225286633948026434372800763904576786747916673145141806786941893067970592829181061563752637494459165110021755141486866015128626411264516409602400053976242401060051158525133710155712236608328175189138544014640198484482676830171508322559795758324339170648051326188997427693109803141659830190076228486328206787865327127037770471420198788615389288889133370385696874923995386934116098669080447074117305162716913976010543597698595380026297761676135390383001494910892190584019042671276282404769863060619255729240869291571028674881132137190192331192815770176063886406678790251769150836929495960860301478463942774993627558603883846660302120343281023716070055072734967721318127799960858960978992087320833817197110218344017543236272047921379708135720728638114185838371610081016307352645714162680827633814045002048462782498344662570179751306123523085271398830938281137510563100739908857843956229107624687519501716213985766613519041047969112015150054046690690433040124404568207188943944073777564840495685292446035142888980011730246537746305983830544753392642330303152984)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6277676490278754709723768946337387525591324339169202720260,6277859073851563233567786806942821689385287936717980880389,20771663546358647826801341780479867,6277832151896347838778481090639355772175426690974252715975,3451189148238760115439303383186719906520746958633153509293223037554649,6277832148973344564116675254231986106742860651662387630063,766340220938655264047988662092748385350137158502371313,6917765260636557795563138558363375622870116966599462814687786738845726936061242152608453503178095622202675199]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 922550304272306361463525043390774143657299784818873852287716701427301337160825363285782885477020674671647503372602407995437171969094740495807150263965804185625673009975316546535154199438873370156930811186133016126764203645384459499615854904447656406673844756741886955006889000678740750165211529053101999979950270079020882038848053898872194133674143031661627163727624962456643086403994448257361992770192636084668552187167973339980347168052810467388578800937827005672746939858294074205215266129619497148036810034880366687695771514929356095774590674319043269793938996411776757465922689652188316923748434881601793675518263127521380929027784180811670003993660726038107971220375571643258711676569572909672531038452579758110123198840286135529083771236837781036915722425360421288872563171346623355195409491180106190672097557593688718961823107635369600145070671932109109835246043936391670158467309138613516326852267732623138660957648725460816702573195419088853810375469483276834596438600691187469282092832688331893928681188002987781015865348717487376188224341217059508847858771067846508055992727507291423005069701893781912925687351328150245647670764960318710633023907872114058168211869629318884734688691575399632915848724021708500064526344463183548191371616311008439523410322378948803633966094004069854631293486761831462100020566701837606896607734167075982964518550011843935172523694350435493715427920025339250711942166415951610144085965624830754363218521636470662427314687070580865641961812475451647299002681889438729831030453228436659141170634125449628172871964644902893349920174291876974514375974676726453855853289891568483161154248632906433469209247008774222027204574021835313532025580763824572452828898342221190680174781543516390720452336379203148854689515617863065862737247796143922993252103746248821735287490610809865861102946672579033815576588626533925327142617868978547301749107997429519097048834119054835683277400825033365694982665244530536120259220735405978592686819087606587223667247687938710931742239350729825631035179322770639162755702445002447831839654656411532584182287339842947028526679086590373640058313024868234420184972660581524187626278138914084959600422643153625744132175979636464541163869135897283917941577594930877519103314868251890992583475712458887468610054206166438643263293029050227341726231207924883244730972488618118191027337813020608142137468322359523813887765740610009166066184687027818162498378926043060962476818355408084859490085720397934255100202156745490963061095439487739036756402655738784601107251274486380408849934013612905599455308896012574720986153382757875777338321123400948013974729179129938089450275445389625895645256136970215512631275829127739002203394954184373313058451799617913181301219893028550379806005538257681064125795838)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771663598343786379918878839361601,63078595913655647069731735892606436301294964143434959254638660,766336931533984541889548046586648698057595106276331628,1901697160481371889523371299015,162184964378319168934962082877288763595,170161711695526164577057000042463776973,6277832135453383950365198476624009241373061931152842871112,2495919260851520703634592944457,28272141502371922890204697415840390932986227330298645225744819035988480334,467374721005030879530593168800026588382517479350925530748464976207,211377918633680103285779022083678460796217679727179996612081933458842422430809739035070806,51428000853634121321391705920503883739179079306881836210115038,421287737822114271904211838783860961779351978413216175226176328169,1897311299071433049006304698120294993021466998723896012996680930281767331271692794,10480908743899171718450463084176837943247113681039503854083381289635990753262406211464043283239422,16414960128488036645814655040619774502511989247]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 18734385880556604132818436385521061392481265482535163623885333047383426390451406374408909626749541418332067690100484944404502520093044413405826388489949094790399879126017489522225469334786770662950103287949723946969834303347132656587864579677373115308736378149471679105453005726985754093313340280164459304426633319220063161024490879354602342914869933535022684046790753885732918644016934233139126365906180658107062267431531990618496735017847810599079553033104287675353896220018993270483842357786495507225986812263481156584615853108742295388603708172628749246614476364663763989671611793443499440016721678779533506514852994832957730508757083263794052411316209801498384604339678190884999387939117450204324222739828238435440014152429905683692980954218888314148338269662379612655143090796562293668762910710375342258662682379403584039623118039633553470664148325710551825306833728700659150369907005448408965262270330963721728572137842323806097704841753368383905881452920118989330404635370672363949091813719194413331741860355964544224552576527448921720415253271794999048332271304680687493979179573892260456153258136995982736294246908099612410772145741781044381676856775780122357927116980909533073753388461539693857616467063085002720794429748115980009276628326066309121079349931637283333678503791436671146510649885713395079113897349523621936145727283567404890452039882967485560074456858980314011167036166373395172336439823512637155307883338533074516896852131928941895360396814728828363319329292048829588896152178063010730088730225792593236510634485722021072274283435770152948662967892676530630097962431364829968608963718442293738185261901405643061949455273422871657647473986073600701470624381917946518850794519683645388885535567659966661432504852931309743844111470688761791010117124262728174313541655587097317528562106712934753057576593721918850232749615725423963417970455092044386612343316135044053420488084526235339004987119575401192143084457248912294936431395132653926558540375553094263474117686718542770454855920898276984324454985450840306782959893171750756574925760556364623877471982800868191178607064708457148281575607973246145653641490963874130026837202849834405630247890387185412418106340376438122918186697913132715772189080885210989156834881617986835273181027875212176294028998210624516201188393431683174573762008685125610361581653702904999179347245336592634912720308765912578889428195250500956729163470577254953088129040368828785822611865114155742978836983495816062609095231536779440765833722467595510499765589815935451802683867808259680964415101891118800077417821350551219382909597737740749443757701376047686358097233620382894002952444306456184312806431887116658751711656945869070984909373893444665562683997210031805989189296285895943575726775190204423124941942147022150606749160453914954156365858669)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [6277832135453383950365198476624009245505258704453348807298,411052636774753270959329925,6277859073851563233567786806942827734014295931274237235907,679656460769571751057072004132078364657451515604344610868878234323,6277832135453383950365198476624009241372971843764716753897,969879473831000216395336790095557039301540514837867664702524526540759273041154648716255720930956268196861,1101574717387369334258063963015711599891708290050577407]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1568481256059022796317740287196871564488505676570504127002851267737408716537713758440956675606121071394419187285219882804450647084299221215687725691967510167174366785918785367975490589694117089678685346767874387807535990925511346375034601345301799897025751732080825501693602055863063303206553967384661156490520000558590219741828670811461520501157653163975187514084325465915763499633766245851564488044763672810217438343036373053641227220770866697365723752156162909879042102791706747883660457972833138852313034322656680816383284616642144673659520190769969233193680244441281438106334565400332036794140940215414264194575625200553577330126439481641580862231560706488001401682772767921800731007082524532864430053194155589266794204460032294698920899520893993869520098032842397013293767750157077216637704026200093760224643968605467035702635918849741983212317403852943804084664592275364614678534869134002132318571683077410876066656755656672942621412352304839204578480226225189229940656563497250385866580183608022858241373705233170430618700311316706918967116104959183760497205021287184050166903654211695152506803386537827696678379406773423208660455780246082190828143435460770466397418150486379008505318246880260057089584405767304483785772814396417375176231222064650693144878197515319834411953461044243341086914872917685897574206967446607755309486372699071268400875036303939628724724239850555498770589250839023980368041478138641867860687991176952730143595283145662428132300684144557861571667194768189771672395101868759386509181222625364362246883898226193038087619020841399492885356021992524775581402328951924311363396167319554708621284706346243198302175728117512797705285155264814348155417197500934186569746164560420000187331151323626215085874673912064327009313193225673179596382055202313584712500413753163745433771325146691032443846838807745025731973960024375031597657917818323628927114682303894259305821803769494238702920571343367221780643052329992020006078218305427246257550834953363201473996994418036437018296360007842720063848542813645336781461482445248990414255090374462743486196783129720361579391650064014333124770913736149032945609958582845788484093671785325964099506222256743595449270242533340764665852904416821825192623975238452129797116112731605541410393236590859019573741089982083585925960898973572917926912505145976711649665207998098454347393428055946829764554460243082023821678232739051541659371652676824019807406514335751727149658029152719751116268633690649223671141994865727867951239013794235023399258987404735518883743530289117988754987494615264618505824719709778541678935968980790316464249068684572914774159234987885546199042037479079193846469680639542391275381070713813228674075315452135086580244739324187428522712865573711262553961804492089479871351835571558066848582311799178696793)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [766336930597336908003564267166016753097286602021852301,421298182992970721864840854900766193117473701346077876986789680362,51428000964381965651827009703547545149162540526770323507303675,1393962748367756649543257446775562184381696,421298182992970721864840854900766193117460404933165735318335182321,2582552815433673669083553021325076729439660079592386312274020011557079915685925493668183128389608549375959782461501429247]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 437617477534108118680919504899249357375350448319081654759194874452082460920338261239727336227466756734735367287210037652840676520930657746655398633474693021511565488535033086471362572863627173809976398662816097181870464057571385614365921471385506205482979612016742322678853805881817869007462340304034891698528592300983678712120512571524747249820137052367662379870775975665287040242484770876147809255680475534918216620756031715555865520956255216129449693145064541307763124263430305091832149072107479536976567028976887638220370569533123445333195592256708382441947037844001643573915900691731023373270220377517161690630249308273586922951469864421876327893849236942781094554174689486366447913936417971729761913629218897066371777553629536824546767447633514291703654870088434495448927096285994870098672067967102481676300742095288540868723412530465686783736233777624274529926997540652598215590033879310225114723585738366397612800111925507289123464684720048306372723894867865923951602285931333535911129237932330341968426924186843784140651048708107526141467230160013134995302945564898059711625389906071123857961324696383623679124103589940961477789741900930926600161907607987980018632191902057731539282907909350437026184316037515472553285075624315905007764839650106169509196112128017317615298870450055826687533967130361779755983618027533163380693862697316782686696537753538828105553620979023235976128604454135555430491086023241282846676409295518096952690007457006680221667089659163022544837068228184735011744544197292370303712061223622951066396059531604112756356396594866225650890123262383940570898100917908056483943197458829680815018413333841316157364915648267603041968053820951082497567380698561311304344162269243843987038299161430667774175372166959192326972180961955173262673073919923976521299303073673130672051914354800789531277152359556313288619342016604137031710084328593588026890582335805009217684855331692168959336071879500064998158390416609310890850315825335991563659684574981700158688705358796410996128809097370601894416279758335097554057013269317441230496254392663052140967722334041102849953617892072318243692539528188760742579655018922712427803320621229270598847932616295552860192788549506592198510600786328233044202355815168987366709370484344328475257901494231058116700519344693019153073833796229598066825488792015995596905657906184011514849320799281625686104400984207491982464394183100792894035287088621968464389101586357098024293658511126988037715430037154061630519733017542573058420493955449583665571725053343562084418730031746849331757382115815787149726941500909454468396216724463139882366950785275343135654771219475522505490463735392219902744951781203036627525238822557225193096796)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1393924196131103234665348322988475764627083]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 140 s35 22016 (Replay.Compact.unpack 140 22016 229299717778250582402865204604743464824801439427977195625283037229812514357886731452941613154938239996539294312853467987141223202596006830187274094699752970578441145152996564863608311529839234874117675006774900899275108879639931513909141127296431268499118742420656522335155096700691235596343670723882932979429301246861682004483946390190940541900408000433185308881530396080336622604409146386568088351207996212281488759163523982091001074818925747696102232834140390680279905767244935515319211805588972044787272549467393172337564612161470705156400272875734670567952544105907043408575576142050921034169643232049530941412798811971664874054852277606813107169484893079857589323028468315363164325303525921131819025457998114398451128596389580456732)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064140031611562720230185091741320856502071319129489408 := by
  have h := step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))) 22155
  rw [show get s36 22155 = 115792089237316195430743064140031611562720230185091741320856502071319129489408 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430743064140031611562720230185091741320856502071319129489408 : Nat).testBit i → i=29 ∨ i=45 ∨ i=52 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064140031611562720230185091741320856502071319129489408 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064140031611562720230185091741320856502071319129489408 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064140031611562720230185091741320856502071319129489408 : Nat).testBit i.val → i.val=29 ∨ i.val=45 ∨ i.val=52 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
