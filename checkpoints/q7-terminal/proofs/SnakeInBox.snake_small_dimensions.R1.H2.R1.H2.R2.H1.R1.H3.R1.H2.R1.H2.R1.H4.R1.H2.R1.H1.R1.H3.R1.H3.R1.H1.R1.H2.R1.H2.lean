import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (leaf 20342374440963))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 18143082831881) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 12645793161219))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 84122774184073))) (.fork (.fork (leaf 101715094462613) (leaf 101715631349911)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590957988797898440714) (leaf 102815008776339)))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043492070650799079562) (leaf 1302559))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 88521357615247)) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 88521357582479) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022437905)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 7084274890716363292816))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528894275619) (leaf 29139809902597)))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (leaf 95119098552483))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156)))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 57727649128485))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 128105521160359))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129204227498147)))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 97318390292645)) (.fork (leaf 130303739125925) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))))) (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026049777679)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416572945)))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (leaf 132503030849681))))) (.fork (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 132503030800529))) (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (.fork (leaf 35738222026805) (leaf 68723570860085)) (.fork (leaf 68723839311925) (leaf 1564735))) (.fork (.fork (leaf 35738356244511) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 35738221944865))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (leaf 7181393995))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 59928551710789))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 8265082710607389065360)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 9298167940976811344028)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (.fork (leaf 53332690018385) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 123710025179345) (leaf 123710025113761)) (.fork (leaf 123709622460577) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))) (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 131407546245323)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (.fork (leaf 68726792429645) (leaf 110016382146554406048989228)) (.fork (leaf 110016824868412175078228012) (leaf 132507057873125))))) (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928)))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))))) (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))) (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926889394241)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3178765) (leaf 3162383))) (.fork (.fork (leaf 3211535) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3326229)))) (.fork (.fork (.fork (leaf 3211543) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3162395) (leaf 3277083)) (.fork (leaf 3359007) (.fork (leaf 3522847) (leaf 3211559)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3375413)))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3178841)))) (.fork (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3178861) (leaf 3244397))) (.fork (.fork (leaf 3309933) (leaf 3342701)) (.fork (leaf 3244399) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10604306462)))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11678048302) (leaf 12080701492))) (.fork (.fork (leaf 14228185172) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046757502))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 11543085067)))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 86871082516496) (leaf 94567664025616)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 85772107743256)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 86871887822876) (leaf 94568469331996)) (.fork (leaf 95667980976156) (leaf 98966515908636)))) (.fork (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (leaf 123155772080156))) (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 136349911810076) (leaf 138548935098396))))) (.fork (.fork (.fork (.fork (leaf 139648446742556) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196)))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 15301640271))) (.fork (.fork (leaf 16107044943) (leaf 17046683727)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 6 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),(m.bitC 53 2 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 53 5 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46181904453642,81369497767947,310099059052556,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,50583172648984,59379265671193,332092513292314,340888606314523,340889143185436,464035519238173,85771840229406,94567933251615,367281180872736,376077273894945,376077810765858,393669996810275,499224186818596,27651248165,57720213543,62015180840,62015639593,57718050858,62013018155,230919187501101,230921334984750,230917037920303,459649822396464,477242008440881,477244156055603,512428528144436,512430675628085,477242006474806,512426378563639,28725121080,28725579833,398961164933269543421546555,58794086460,63089053757,55033827390,63089512511,63086891072,34536232497912903700546,178141555494979,178141553659972,239714206650437,239718501879878,459650896138311,486040249208904,459650894303305,486039175204938,450852653797451,521227842523212,486039173369933,521223545458766,21745864784,25503961170,29798928468,21206896726,208931102888023,195736424386648,477245766996057,490440443531354,477245765029979,490439904563292,208932176760925,204533591281758,490441517404255,486042933760096,486042931925089,490440978436194,481642737930339,34536448719079703908452,244119770468453,230925091967078,512434434576487,525629111111784,543221297156201,512434432610410,525628574109803,543222907768940,525628572143725,543220758188142,244120844341359,239722258862192,525630184984689,521231599505522,525629647851635,525629646016628,516831405510773,31947657334,33021399159,31408623736,33021464697,31947067514,31946543227,31945494652,33020809341,33020285054,33019236479,26577834112,26576785537,22281818242,66311590019,67385331844,65774129285,65773604998,65772556423,67385397384,66311000201,66310475914,66309427339,67384742028,67384217741,67383169166,60941766799,60940718224,302267762492004626020765841,274910391472274,266113224183955,266113223659668,266113222611093,274909317206166,274909316681879,274909315633304,257312835670169,257312834621594,257308539654299,556419732115612,547622564827293,547622564303006,547622563254431,556418657849504,556418657325217,556418656276642,538822176313507,538822175264932,538817880297637,279308438048934,266113761120423,266113760596136,279307900653737,279307900129450,560817778692267,547623101763756,547623101239469,547623100190894,560817241297071,560817240772784,560817239724209,543220758712498,543216463745203,279309511921844,274910928015541,274910927491254,274910926442679,279308974526648,279308974002361,279308972953786,560818852565179,556420268658876,556420268134589,556420267086014,560818315169983,560818314645696,560818313597121,552017925607618,552013630640323,30507002302834934255472677865918662,18986355933254229854498149997875401,3723878398533908715133967536331,35421856170492501987533,295012731564574974149791951,2525699939344351588941450088657,295005647204103767823323348,3367337155829698736959615799509,33588581533914097254983533853282521,30506011840789485172599468301488346,25962752021863695240977312612389083,311907879299243541086212317,23909610725211147210974,2416152800,4026765538,6174249187,10469216484,36780085478,38390698216,40538181866,44833149164,3490025710,4026896624,7248122098,37853958388,38390829302,41612054776,45907022074,129756600832251,116561923903740,116561923379453,402469848453374,411265941475583,398071264547072,398071264022785,411266478346498,402469311058179,402469310533892,411265404080389,411265403556102,391704363136410020340699399,31289353326164871090440,33650536567599693697289,394124871286943072905269514,33945864629959086248203,472847183614220,481643276636429,468448598135054,481643813507343,472846644646160,481642737668369,235322603573522,222127925072147,508035851194644,516831944216853,503637265715478,516831405248792,25962752060549764190503219527389466,2525699939344351588937154498843,2357267556681259372349974155548,110874169631,37635807919851809476897,2079965361398734984301899256099,111947714852,111947911463,110876397864,3050432971794649084212494340393,139587144321126226558567657786004550357399794487594,295010370093067964573847851,3733767402735228284338795843884,461828554846805744978694446,461828554846755158853521712,473913975381508598435877169,494455678061052546466844979,295012731600610359648588085,2060145022143449308805405741366,113021456695,116243075384,301056917940763964056211770,291385511383846930658562366,20771653705709708026163038458679617,461828554846805749273661763,295010370147117758516138309,85080409585223917500413821525277937990,278084965896596592349352264,291386101679666085457367370,3060342529211794655077981491531,102823137613,102286266703,113023684944,2436495720376259463441191375185,297423793991242605182685522,308311653576219430940381524,28042366043830084112726,229723062631056051436032343,102284431706,3773395991840173693419877044571,696981374102783336584288512231770890441052,110337495389,696981373615926277934134157719443315626335,301050571450086497807700321,308304126367774272855937378,2198811231504886504404969623907,162185370026511246986551563982979010916,113022505317,27747218134252147839335,2535609513438380717716632736104,37783417958417406103914,309521760131528172886528363,3783299521305122794240196153708,170161387127468202615645079795671437684,470287788290532664729211254,105505984887,470277161668759962972721528,67797605706495997883648211980384342396,309522645683378482124132733,301055294375075096216506752,309522645683402684265075077,20771653687573164220604610439745927,1881890119114936044387171766664,24015571433298488652639064568369545,27009186215327559356810,302266581756288517379789195,3723877189608053071708579172749,309521760077484981921517967,70456386216624327301416111297609929104,461828407236833154376339859,3763492480381354750471275680150,309522645521242297663721883,10304702164991478401066422056653212,111948763549,28883300220580992939598538756723103,301056475002715806500065697,309522645683343297752043938,309522645665370692764242341,10304702166201142054406405964435881,20771653702081897369456455469699504,3050424501049752422387882791345,37783526058004213338547,37192671763905632932277,111950074294,4129922732009881355041239863735,3793203041324257920268678074808,102284038585,309522645737421677652578746,3525797111177821447951515521467,37634727005355653271996,301050276302176920407773629,114095002046,290165220424088119545827775,284125610047548079492993473,295012731672674566863458754,3723878399419406515654096589251,1881880445346907620353327534532,2079960525695456527984223687109,302259054529800367040696776,2535609513438380752900200042954,297430878405763610013012427,3050428136091370625695795515852,2535592586705838537843216519629,309522645665335495506235857,2535609513438380695726400180690,2535609513438380695724521132499,2436495720376259463441191571924,2466273982050450724810612576725,36749283289814641971672,302259202175839138057359834,5709671416650001301305059532034043669516685787,309522645611292299977789917,308303240906033336071000542,37634654943360616010208,114094805473,101209903586,2535609513438380711117683921379,309521760131528172617109989,696981374102783336584288512231770889916903,3763492480381408740881655828970,302266581756288516842918379,37192960000856571285998,37488324078818037895667,37193104116044647141880,3525793483219698919142050632185,29856974740725743986936139547644410,2357267558304590876233798455803,308312391481982579375968764,301058836456188620449812990,5709671416650001093298491492202667134189605375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3011656087278661642563924269743210658968637023975092032187823652592435611482391056135401839796671845832214328112402906395005619867695914977048049440292805518855004241645694236464110405111460898473954844980881337905248834465847831576156223646952159661193743998411924779283653242904117752794498724789878937702145048585252783676596757496665814270108228375140089736826203677488680597744269168554427421653747333682676346113126657929843130982613890186084385087081116600871256476973108388527533054723405704018288169524004348080768750968348960342647736654352154440948640358845560098837538407947445546423439690427386844705910047992288553983574518316831002680730855733341373585445061623964603321561426142086454752637349098076491124919362580609390173749167919445962594480771163584032015298807105251023739185197274528164362020479787829148841404787349559453277087621716589423501667572934102520240552052933497064705819084592679541200206688785510249545416763383959847266782324627295078424896474436458403364001145545970531128655239536380194302621500432346100457574806673157171524087599369223617552037877731989421617638811088969070182792366893946549220732502076474927487909035560489727131937426731162032704811324218580234629075519293600192709013973425667143051804686662043224324382642367413417299331158398858700818725603070109546474579822007433535388667346630723390118939964163081890069529147367531282191647513492602297560600995194320327951774804101782091074154224524032904683986546560996120828689389863686207002935180066527982239781883612279833699938264494616087060609182739693583443627092420200632468224898458802527009978923754787374653738260549716952831451618248815694280776186498130846564659618679902428840668409086657793315652296369945744086732482555159255013844865519879880193669777297534604611086990742952890210718339106130588350556233654620558604621568725911241453539704839984229478365547875964592157779981622635987675467864611803801102762917050349214329222139016953197238751797287704410652231239849373028917414574353701352237440714008943934896993109607536140610867851204540228489911071751732442063310383450967851207876051758674216769216173724096214414400525494995619885309377241467191351761544541269177048087450553565306018960072576535926312193577238376404371906455068113647766268905508570948390178947749877207575619162628760530615391414228822562495703421109773674158833487904741907058256696514026090808174941636654943963057388476856046984811950339803556859764853035292072214779723723041757704680427743014637331515891807229982419910038722392481730774079880943703918032577593315040499925959571272117489754008017644021547085850979248315007273586205789157507502276043274873185953139061206092886495129562584840734419044290625538754604430007507481175393036704630123560325912306955602498999996041771526755108473631609956189379854970025528768159798808779418694940730257859012853627441286850543509145666403954221374272671595986976673381232135590844560271326221371085000251611731984671636580871473147270151262063418024831207746274808540604588861680868175121827528965786776993227469143403359312472205806587951207274957240349975096181944582901133673299341390449346530101295889309474120513142060996679888239305382048914192447325973953056246033166756321266567391885404897107171173444721490179866863919771168701592073044207853664426116843603456640744660369680864477248155316849986317390998995333446473961661045116689022248164698094867253898350599722112532230260948930780287319073996794269991632156283167816540352951615839743939390283982696987918566704080940836879190155395869747510993073328437308522332514870192431159308704515778612196478835603694634173151821776648950134852894518072649680624849375896223707782713131810441998230203745164618293651812867828934969780032876491326166842247448816217061027290948574819509268353250519704031582322448856408768476774052548904148741435911150301523920006727636015924525937785290918803475705185847561271851700431884252824572032096489742514465297887478147139066628853709497229482018926940883651976762290196896674780870846589274732976573191472545062727929097211089892727079266680957425553155138505864887936696290847724316274003248162471866696141669182560861808547755009978469262027663601534437242049827161694932064433435411487145402310003813037206824519615475887802665864487950480214387550103074924246116036861049234782954135383705602)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [84416119848346442007584596206913098243,696981374102753626023345663105172505924101,24989077542822864908519858592584198,70456386216624323759461067773664432650,309521760131547963826409995,372358007887384040822149645,115170382350,461828554846790351815905808,30992789678531565876414272769593873,30992789678531565930457468298039826,3733781910583041524623105069590,30506011848043778176238361639555607,297423793991242607867564569,101210690074,479958604479581744309408284,70457359891139638563532955323616924191,110873776672,696975387951878086046353748768250269405729,115168023074,116242682406,3773381483992360453135567295015,1938453072505124126963317885607733932200489,696982703574227489305465605738508566008364,3733752895034952956850417570349,10304662541229516724192954207572531,302259497341767518455140917,3733752895034952956850416652854,3783299521304960605267365433913,2416735828444972180940004954682,114097164859,4209150892753042071183292895804,29856974740725743986936139279012414,2535607095586705468456820970057,303466651661380148934578763,3723877189608053071699988222540,3733781919733707576651456385613,3723878398533908723922275439183,3723878398533908688737902826065,3763492480676610742045980365394,13470989573612521290281505942024016437256327765,2436495720376259463445486867030,3773381488715303467134850044505,25962752021863695313052498836361822,3169340499331282292443806962271,2931643918988356115240303333984,2436488466673677724694029636194,102821302883,696982703330828645146361929322973008728679,301050276356220114594730603,1393946131070648503378417201441924876604013,162184964378319173067663356096038965878,113021063799,3763492480381408776077034001017,36749337333016075899516,3050424501787622185336264856189,114094019198,309522350517430315079471743,113020539520,110873252481,295005647186089369313841794,302259497341767517918794371,2476107384224474260752938898052,305885979634683029876970118,25962752021863695240977312612127367,28558900526089675536221329599468168,461828554846790343225610889,309522350535497504375313034,696967412583903376551116235834102146798220,24015403004543193405155310282773133,3723878399419406482655862362766,29856974723800044570495402229895823,3179184781248341435964895007376,372366714822651027402134162,372367305118461386107785875,3733781910583041515824864039572,1393962083753946957825938247001809552675478,2466273982050450731412783043223,116241765016,30506011840787714231125196656087705,36749283289818937463452,2535607095586795566837647446685,309522350535497500080345759,163514598081719703039442565708676731554,34831632655246777520804,3050424501049698372594478256806,111949288103,2466271563903663596975080739496,285340734711801393967174314,696981374102783355927101626065837685215916,83086648750900355681845256572353122990,696981372074324490308988527741520248083127,23204334447303388507430738125689529,3723878399124258614864468775612,9317956058027188911068416241286539404453251273538647954116,32470161148251430589126,9220223581589710578770566136371729792775702976441353769676,25962752021863695096846731642180301,30992789678531565876407676504609486,84415795448678549124518348053125010128,454574999821002989960434387,3783299521304906568672933286614,26043881735241000870702729293337309,85080896283817780883480220993607144158,10304662526724178028491843487175392,3793203040733890052314860622561,116241961698,3763492480381354750475570647781,114096771814,2436495720376259463439580762856,19959772940113096557003625862894314,2436495720228595412469614744299,188614860271684261275112174,33649779844097590301424,35420667275173707649778,36601258895891119215348,20284846164662158320711406885868279,23909718829193849737980,696982703574168056086794538922665426522878,23909772878986988360447,32321614270791040504577,3783299521305050712447506158338,85080896432399606458278514808098427652,83086648750900355681845256565642007302,270822406301289403860783879,297431911243254763545629448,37191554706249824998154,34240472037204135482124,37486702611429177889550,470287197922664710911759120,459410703171527897864082194,30506011840789780536690616122512147,3773396000105323967916474635028,5709671416650001142840272022768066078206071573,2466254643221347166923028042518,2515763782460643874219018294040,2515764992124405309390612992793,2515784337298990773598057009946,2515784337298990650452754699035,2515783127635229215281160000284,2377133843235266624492458087197,308312538371242875119604510,278084522940441686430323487,2218658173032152608243228480288,2387030109256473946003744887585,2466258271770738283597288837922,170161387157173928150219427905388024611,2218641246004390461198912328484,2278072040624018564600384328485,170161387008599358048061608591216218918,1393962083348219515827363953210204632257319,170161387127454899856350289872584315688,2387030107042054009225672004395,2466254643222373994235138282285,3763492480381408751883483222831,30108185147923100734257,32173968282603196322610,33945143970446965805875,34535439789602838221620,29517817271173190390581,31583672463447323906870,29517529023204852634423,29517817253581004346168,30107896891158669955897,308303831273912288226480956,340930363831955191593767741,442483380261475680100225854,336094070185619924984599359,319167042135229309839872832,324003336069812544786797377,355439244482743809409618754,423138205676134613663028035,308303831273901293110203204,253902021312832249476518725,2317670402008572980256427610950,406215605402765844656952135,297422908529495076428682056,279289906697023172663087945,19554540751508868847430991642235733,1257898213499540007081870234454,1257898213499503969488221246295,3763491271455336935668464653144,3723878398533908715125376586585,3783298311641415378067088446298,8600633083084024328786146398638939,30911660032861337989466484223644508,35049271596843900279592537636475741,696981374102595161235098419262847787504478,493256788495342665231176543,493257378863210619048629088,113023030113,104430670690,104430277475,475112864947218479671546725,475123491568991181428036455,106580185960,489619974782594029768020842,489630601404366731524510572,109798986605,109799183214,282920816586768161509872495,282920816586768159362388848,282920816586768155604292465,282920816586783554941096818,282920816586768157751776115,282920816586768158288647028,282920816586801147127141237,2317699420803900954982858232695,2515777080644479486748745667449,2317687329479237126858528920442,2377127796244516895956285657979,2495970040015913402349822808956,2317687329479093011668305580925,2317687329478804772491765748606,34536232493501968683903,30255578934535570723712,34682797512225863111553,4863988760683451268,4863953572553266055,4863988756925354890,25680714368654209061773,23319495072034088424336,25680678313468911031187,36602663928806581244820,20284796639806441709928708836299672,454574852247070182097589146,1198451700629332496592531133342,19797969280834683930549271726265248,1723408403692193909041206793124,291385954105665107338072998,295012731618624756815860650,285340734711818994744169387,2099742175634949512620741104557,388084079742198385351594926,3819512132756706224,2525695107773648276458404778933,3733781919733761615448401384374,2476144861072528324441068770232,2317670402008627025684533744569,26043881732822558899625518589285306,308312981777792936201655227,85080734133505068915752721102109676478,155537688445777277235920120474265064384,696981374102832883205835612903788915725252,27156778182317086839750,2476164203885642158507327034311,2525624985795799388758018593738,1703601363063627824642283934670,210376116185319447156626383,188613679680063543058404304,308313128739110827594748882,308312391481982578569745363,1328619228024931396194343736806645947044820,2476167837747515523384649094101,2337458099824385558176601314262,2436525944407211570107343934423,264782796933714012697236441,308303831273901288814613466,11151717557364347468128461730841824816100414428,2466254644403037672546587513822,282914765478284221047968735,160190797717480926928280161294508757987,696981374102783355927101626065837685740516,2228558066273847025726294823909,3763492480381300689674970960870,2535592586705838537851002164199,1682441102791253266012954938738618488099830,506861206587800886386218523372371395154991101604235049051374654463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 139817538732841015576805391744416744710428943795861366800995744770014957859362122304221303846438690944381040382389866190485238866107080133235149164708018075565508024458956890020378147323878089885402210244083180375347758180060203398783508944993667204224762341071663777937003533533392497341998806994378187149087918788094800406963993252775084856936591378446675362435791163966247524047573970746146993784568690616343999706556007097780719092911594501456804872608833751285551388552642849799016136418379947239595670411060914377617529060393572604885672026368975889148588730634952348672565492658545713444566700622526730274565175924714675783403054005293882566481905514596850545888835058519387187471848366114736549154005208446697151032081542385934913886059317699443945881401775889263109572983469029160533840768132362640196153517749332059028018786226716800996783440057467343943099902445625372790116188133638905898410428480521947405836054674040622143692012815687530477920510545536187940516215060391349473828653992340654829660700563388369446025649667584412794374516767272498625085109357053305759925728183103592558790397478424249746645360506939975614610841407748599052972346501096562895719644897341961770712568625116880449821516416624902596775772672551814037534641208845100681015421161417894883769171132359400338136514944905921978685423149174091187628352971169718635286624704985430364033508547476636219488415979307960046508367650410600103473214073247741156671321247695900746375092980052599024579734489889043373833528994912873779650925118529977674651345145370834450908848783922845437185825040365104884305628429060535764815760407862852080579107648109332544293401948872917930368243038348615628116325993456668759317178994988116566452181815745410273224376127310879140142481611198452318753660536430874959566719196967511925816084068497310492865565497300770597474991926545980456614321158924655488627197180264958379318975372671919457136151126003539596242362559313803341580846290507574635286599802879530423305574952109630066825246087867647925913161323981316694869652486952397019958409729721451687555257646079332089604572165885526763546952805276742157086293282395561144234586707030280772440891975438389564871316283502524392240335792388461847660983713796436873760220686732151991735293497042563887906314066453624268424051089176411274785568991655045568132417968882783647990955775388523473630962227252128602267285836190844436706207681493126649875384332329329316525096837555584227628784694977953773918308791635709469266439689917486181927514497535588437904273559589814046408097545296651459794169503477172431627439601702607861050968477028795768209237516041709118680053899300264272496615361054491789672405809455749740622754447557516654030967918539628253914908868945028472011913403977951305299813393138597464850242496397361116474801961662341258047680559473030724050749319663380379223922995700670316637450463996651138504189062214145370641946256286717191559030340320325185382059506217945888090854000396494246820938648106292146305507836220490684935643325832846327475607510931367608514437675145984818656489446546045279577937100906380915459930786354002740254890059105542313758641390567505501197496524031330940453124791319337531773597801177218087933568049061745951090967250833924816310231006331651875758743150518397772273899869378227286131895261329176342707644229203600553154452711224544277612937670657445622868544213600391254463820322433596204678310367298085669382799180012970463091663238983861213725492966954508448623751505753750257351679396658316152181971348268631691119952744196217608911905638368703897484123493152915637326489210420595778013106651802106860020942569982384204908543679804783137061790814404765251342401510283588956885192169529089050126405175861883925074378057085342803027792450233302626339986435627324701763151037043641941180936745969964099856957485760211153291151232826481367545328040072263223936920945465493767320992115587668661707304411946740858688597064760983401806170824)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10170294133399294109311005329875657360950989829,309522645611320888086336518,91546620940,85080409565402373451361176314947867669,4129908214716200112151453111318,696978715322273223973710376501422668944408,102285612057,24015403004543045831202720606360603,295009337021220287104062493,277153449228916991009379161167478527008,16770857370669050256152377948602193532389823524,31583672470044662273061,508966625503837137563948070,3842681951956134581177951196200,4159633292952730481638818845739,244588337076039802588686110220977738796,279289906678997778231399470,14604939473534092629258219501261874,1812561850579875405708351378485,37191933081186291553335,163513705180270131314024230653755331640,32173968282603196486713,34535493832798366831674,36306615475246240863292,82955768893,286549955535098258517791807,37783490024808610927681,299847992139194520522986562,170161305997832209107589792235242361926,309522350535433726526886983,3060328028448395935792596390985,304672329250560599309292619,37783526057994817868881,2535605884888971500864774476882,2047343430893508856518516177117276456227923,26043881727984345999176293940335704,2535591377779136125314677609565,11419293828651806578145827977034045148048266381,7553024106797208068991250214271067637046718848810766963856,593522905270037535316515603550956085777553,74445611944436540189942995701383632021,2535588958451757370159563674774,2832520458062155433599218324632,11419293828651806548417124881668424205404607689,4040787420632753455921579234507,117291216067217618419757989511375169434893341103327,11419293828651887262070203978388414733187454208,83086567542033778560899223189804324100,10304662541231287863867394925827336,309522645611320897482626314,3733781917667456045622029194514,291384773153545293903959329,2786652447416341894574098902455994308381098490872475865594155064078194839005304197,10304662541231287863851998541518217,93546855044315596080309807113174816259634761700746,696982703330828670540887690939094566999436,287759176754973586400646541,287759176754980183470413198,6277856097503389589857016455893455211166520499556322252176,2307797108824511213115429229970,4107742508908418451,18662045389796670932001409809126804,2535609513438380746313332135317,85080896432399607344587011642351162775,2218658173031143797527308801432,17363723546047054487551114667234713,27585275530803593029029814809531803,37045314008291889780125,2357267558304572857436169508255,2238421686427551918456736683424,295012731672674566862411169,263883642161099218228120454721857394083,2228558065830944903022669632933,2047343430893508838378135556919698744546726,2069121502376488532262019579972065099388327,2416724951802412882353000191400,2337507670653596706381431477674,11419370051901996838603929261959000591998784943,1328615238961551985236105982890215088199088,85080409585200949090504828480282990009,309522645467177110828193211,1393956766192847474210855611192478591292863,2535592586705838493862751409600,1388516896887678726222996641882120607733188,299849025210844260129281477,20365995605281247586097345128961481,1312271051200812572689651131611051885204938,721435948150249807022809072938454409765458220705256908,5709682307679990442941291343284903423822796250,1350403942564537833399225782042702287705563,1747775317402372344328459111946112991106530,5709682307680071592390374684877676746204812772,1383012557996166348421365215311372691117541,15421787220796501000415195520642168469587456819084578258835478037447199017051808994815]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 30166888915376887553415891650998425495256988980199792352933750519199249091293221687316492314241138472058273368358480732644111328346727213874543417459944406589484580063552740370631727982916629790104033040033250703264614374666542426905774036267966983839059021885206812002719088190830815319695821591966136297418549353522553419168008724849949335263841840062326901250899034723933053330929138268483460755876902625951369697309095133272060710765202559320177415045298069493323472434703907354387483950299113535537943093730225725302169399076521682186257186450643671213670274537768849526975260853692908530658638277349196247308869535641872189860390277278919685836214648246065949160360936794591988620595483208135751160651429005499896327886604430810752211599949554496178315166725290506136382936553774251374858431699828699717818123937814571013922190507507640960824045370296313648504284212299087581166032131698130812789542177134966182536302209948427972624987526712915700914439906387029204267047516833683453636574111567761183231732034147183281696971999874004776248264532425958912681054713748738121449770182537594753307343691302489379774527852144925400781375723281662423360911552896958696903145125677879534768819520973050968041423285147969039703218987401756978394320191588626286495442680033759093552137423829066787217483640754545363110636937203835675492425344398654572429649425618306240355120109836446102989498339142681707543338741309269188191176698518887176475381448629212508286216919052344207059998702538457760085998916518831903876519171625292217709262445960076129569596065931827850268014475702799401962452353784293853055672524128288256499610465172087697131164646993042895931001579522829589618058270323383944469164743328437480023730620310162021623616918907857668205859933131595940595382991294767994597012465243778307488343117624312830225835282816194988256614852183581406366112391272990058927849839245150838154620922264754755071601071812574751862046530124350562481294341449610403793610310901858387878395476132252943041415083582919054067551288128280003765434177099312162592276010068848857986308145621738222593395937477667173430581091096805834588162635504338449887542903343741072900129958737015399552404268036786115776352177434190723625785041765902043761822953785476768118674594386555937309411913910600784844916200467421631881698975606912415399704073118514092113458794131863170824096556823954322464136583807230231560504078884693148189940428611596204103349615991603463013966339290965505768195373455465185935916352488894134322069326606758598110271777814595380189781778435975244083570150294635195098207417513707992137599668840276289400475305067345318622674515290816372685084488447801643248012121686347235417075453895343964069390681978831448426454132985076581027813379094704472020331828053741124336391567062585120115059878696911138998912977788777460814951108731126555501429807932014254065755456074375884989772665587720344776849016627227644844210327351286417364239889524841097349141781161437630841708422522173633249858234947149376224819182864051653185696609334642630513198552867535268829717596331933368479902132770560347641788243503023613954431490846201877195598534887762375486145710664)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1306842482524385574556685025019616601577022,593522905270057345984512122461195089155736,9006469471060053321555280466482843,75529227005228871135702047815395484618445000926974101063669425,8544983076336877120143674544218452587640715266198594299206194456342966730620313933124530326083328,164178806342230369147424784305559049986,18554916986551500107475235410414062452868257539,85080734133499023252970383310096471816,20122596786517113258000764537804557,2159163297520647770226830481167,144902403591351316127886677234905126684,15172846946064592977805315045988127,1043087759789181125756754085746545281998055549356081498469383778768972371527975885046652213052,1043087759789181125756754085746545281998061538590504926135961206941466842246836889599555278662,90257227028511554847461526332459505406725194028884,24096770406033785638477357816878937,48213928716432927122270042861261363109179630482040098944587614,194660524026999681231361887,143572851136438699122156981934696306528,36455018197933184128866,1361285005047542407635135691335782567384931,739392685608454290871440583722113044481442204787971943,51427853865775282844888041748148560583773311458389348891006835,170161305997832209107625935383618131830,11240871501604501572261702420450933327453788043,20771683409009863266485343301343121,8544983083299524172761498504981201366180171939102392497541632605891377190490206806823518646179784,2535588952401153197015162558409,315253330006379626926529894128159829979978857016779631039506086990312053802472170974081740925812960273791834680858612,3208622038469763852172848863390300980776796022747647241144541765310460,5493098634269384694788341148271416495328104305846365132799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2758662941654359597882788541108384285219822114431179836665782545856943826212131474181428441836882648014200632438867107000367142803719684691323073591543305769148302701361238678580217827728274999521606807062158218529512069562522892612638747847757630695031761090913399692524565770021086027185861562328477846534915545064822499230544960596644007995548247536484577913452264970715867383926105108066136205713792474274054513594654520283683694129039850492390872163647843158105630533692594338525954923224478989516071702681109385689206540377230027030000719339076467666607388142797125890643371571121463798720282785271117676750645083867122386411023586713385029203346748398082850030106365126263639052171380013023838258307197736656522388731248788081705578432022543620484667775054195015390529221679631573515202580072431317958832021843897847820474902693801945839696667679710571801988804693827452616790773646489060456886726680336908170580427059218117229456521197094235127647064869983082270847609855816648471295624229053309285781202855361698731641785514042866334828286459174208189505473438538043968342212672012935266568670965037853644519842759823530883996135159921588404373819029466376898883804453069795578095805783822112699566292031660217073008871186114248598857892412507754365813615495411157696893620075204667674719465557924517048381980288247804799179964187959252653018354676911891764947257391206254020642826870128056998976102667896752450102060990392766722218122586629273760205951473738799500409337551675681539913107924809548754298155167534043458622543117072935621221931636543122890335760836195911450515110512933177014725857242910442859394576440972077258622067991162469556442509247811133621190844659240209890058666043868509112363997739045722375666177048991510348473703631369416719038405088637163497561871842019444951602747929701550863838945375624613210518705385950752604006532636474126983385822225568637116279656225401891639998116799407441890927101501929030725152186288418407025388008684687070226620286218260883309308515554360718425026833518784881999214291700135562816259441094139154843643618015735936843391759286973788160995356300811465693982660201493605539801273818670598893331347241750247764920193250715349840336036839514391795579020041154771877625720230841820238545148021344647563871543297610873824205630409040427546536727492374095307308689805557090137375606827774649885096172143253085612673891147589578512833954178023325003064980874326353261704027383006609723227858512927316251790608527259565102527378028324934412540818863511897361031711921314173850484920127231386370457397088227857154283747040975480780720286368934635487761052577606298273173204651899903296387082872462653163488270730611018297796176063427844717381550181764169849258677761639188349460040020355087335730706171129733037261899492627639513361270619869641687448424851877194299857829456114569846946375292782)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696978714185903634628921937929201616296023,298634195532309352269355191,34831632655242214119775,76332696027358731559641257202510552594109107528916596548770148,25962752096817538851017280992876921,1897365582024906190339360487292517408599574563009348098078939821798157902974687724,2436495720228595419067758451181,277154422952952319775224271699652516338,5709682307679990442941285587846704831793732086,1339506269842891821955375832548627236919799,5709682307679990442941285587846704831793764858,658865760836566005296431331679481878944255]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 47998082826263565109236435622380746192906482992101656206954357070992946775292726812533519416611857522864634910859429478005875445252621351698787772511556005101901294443721476276949358112791123271422955664773645862184468142972070175700023163273727014336194670830376188908571261747891377761323642041477489824267973602199173880014979807849717917770701574361282065634296357740126051437019519738147874897434877166619718119303785531224571665645534375548795250818626721791122273489708882326470557350297293976970980851573461937186787163459905481468425206306122438503321321032419613489562530366532019715306327828427569000488603901419829086505846018054310970401946377174847746922916486824802209885925707455156012153239054355100271915846294148303375546663282003450776366754857658729151978395855640566803352534925350166543314611816076603983293765361920807262740351187032399503864923716350653348130714175359552697106211963809033456888955740737948750595190271379808199996113039218406723302057739040629475568621330062766031396075243699697137484152642126854418801365697917639680983867082117817481065462496409675075312179181982603502233967554213330683703965587617081907977255023136649944482235782858655213200790668417139712206925047417662520125232804221879874974877536535679141515785029484265390443951852671710089693341068148197124561393683481202330541618192330577062097968770396028313106677504067886844034373278209893818369690159994721911183939436206091315122762292127270643142853555332279563493873134329559096584797061042011492361386672898255813636942933376320232794762574537809076598345987884641736080475283926889131771930998625220258018437409303307391130235570157658143893006019238853650318042910680455548811167809249544271764038828766228704996361656340681470079487377019424573583188982120262312473613441842962994394009272792349364251164427102183518851349863020935683157370156133315620801877251811453381768046635147229698931029170880278842491021407983836283113669541975182475815088538837122026681915498591583183749381581913152167159070101049358483030521405341664959997316298733119004461853371667904487554748487116941620792689747874151934290144442873786749294301184235298217133571432175921776303827963611916121988644778852376551304397164567244096036278468083629050641852300986400532757371870262690522226196939569232052743119515933756040789102629004948565781898519976245933996701767806860403119106795895200996206115516553304744345896189787913558117496453262533702935086523768587211802675315613900797478163079424121450099371603891069017142577432964767328036365486836597547414631102057655989454406223334385817984245885704714344163890915814032834561842527304269044041940824919690921329790602148146006810841476245240716682361217521168933676725518979203559382300833232552255310772828919539712010780073361187630420088391299191506546645641878653)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85080409565393908461938744081897003521,297428959638095568348846596,696982703574217583366856150860193460918789,309522645611320887280114203,691536856150918650112532729344155108448797,302259202175839141010315821,32322082735325394737722,32322082735325394737814,10527198652596599713235415390472201395166386847,3451287888354842043428041467610416045945091007978346803322607241140897,10225193418219527299371861103900852836386578946086748232374,28042438110221288938168,3549179592655149754,1361287663909043520254777381361671472126652,2357263929903800535059519707838,227305653569584767202826944,1361289658887129437629985866436475190385348,1285060426603059688532028570113119282404037,85080734133492979066594167933251492558,19230042004891512724025267222092495,285340734711810198651149008,259947093583189105867266770,461828554846816746537982676,30992789678531565876414268742539989,256315296249730074923408087,309522645467199112336874200,10348711021246370510237513185334371796296538843,301058541308287839143500509,691536856231969060364920366684918390987488,34093618750726335109861,1782829525577892162237975370470,4143813095423580905,461828407020607583086942954,25962752060549764298589608973474539,273244834714925284021345004,2535607095439077382511394200301,4050661917871631396599383661295,3050424501049698372587767831280,18243686561005654557808087485114705637470837493,388084079850297963568536310,3773395991840137655824617052919,24989077562165678022353925388409592,308303831273907890179971833,37767629814548975821376979545712171469520446853859930373233453,3423140386208717617,10142403264407387126731452154420018,1238086335987229873867779775283,309521759915285021760068405,3763488853161210035830299433783,25962742176372263129399068762053433,2278081712620871291992487631674,2466267943767591010989392141116,15416493386690639870343116580035392,309521759573011450078993217,17525824341162468728607610947967812,31288920883831541242694,304676020545159103629892424,152211778473264909495234784030880570186,2515784337298990635059591912267,34241282748907394603853,32617663014660034665294,35273309543754053524303,303470489178635823590808401,3723877189608053051911195859795,3525804365175551058874964515670,309522645611215316981881688,36602664199287515421530,295009779797257610433043292,270822407868612443466767197,2337458099824385562577063779166,37634781048553328581472,3050435381382074904257051630433,36749337333015270103906,3783433712218764044866279119715,170161711735163211439886749744585644902,3423138174298004327,1604558906218305766707298179945,1285031179043337982554932309686547303930733,10304682343441378528099473394310002,23909790886787887799155,309522350373323924439931766,44214974365898902536844484252674918008472383724408,305892768721132856131066746,2387032521352242679496432884604,2416735833167915194939288623997,13203217279740861646243362987357512375764425600,4288379048182855850182652730241,2535609513438380717724418382722,2505873560773170629250093292419,309521760131583148199025542,17039446328262478808116511819330506884757199751,297423351269384836153547657,4120019202840080170391631829898,3050387024349290319090063022987,2535609512847994848568916417420,20771713134087214659384079620971408,37635789863667294772116,309521760131563356989201302,36306507388855183973272,1393962083753946968700809828718142380972955,297428369414349415783275421,309521760131563365848554398,166173459731331928607828339608989146017,2436557382677474330519436204962,13203380631230153812631440553786947424513825699,3819512132757789604,165508440085283669839720888717013818277,155537363828188413600327572470822214567,297423794045288006176938920,2476149696628070683185024572330,238184952586128548187151275,2228552017806835285576793922477,2228552017807249618943145876398,2476144861367676229619079420847,272040631477986096472169395,37488107906035924114360,25680714304861597834170,2466258269556318346819215956924,2436525943521749829172438277053,35049241881443712377145271124761534,2337458099824475636768634411967,20609305291146395414755872863034305,256318840042486368486104002,30830500685096632955841576960924611,168166165811068934301803549319557422026,1252388661319736990660199938213512211209164,36158428903343928515534,295005647204103770776640463,17687865733289146659803410784459729,74445774203715786664649797383481400275,36749301299813494135765,284125314881608709078588374,24014927624686742370886763183381464,33797732162838648167389,85080896432399606901774991719746804705,2505882025615091047742397357027,20609275568500769161980270103895013,24015373314535170207209913720806375,2436545286334863663240038783976,3723878398533602450560311925737,281709381649664939238497259,149555675508627120747522684244203805678,307104349142302925967629295,2525695103493445145635467238384,217629079942488143663766513,33832128924828120125821589575048178,270822407382285270320552947,270830672082147016885279732,1355847134777367443422545410804162556206069,90989450219101622767189100175044505970136272739320,10385851600772502340019491095223292,2377133843234203759587235863550,299836036667092439093910527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 155498404004230862301912484107378206899928133829816207516687816034064503353573889741313221792451999600917410338247914334301919675266842203677652165722767726747707821555340932816127556831334914298014753853664407368874335672261905341391533789826005365792183736331753266088990319703829157323615124324545104027079650120974894271481275021664611109191790859352544467917071590165999338914629818775972028081711627117007993935817017704055041310297597728402411017185817116756457238624488377317295682362591528683795136999722445524132910210926755085630541806360293524938852345765924278679857048184176797578638227088643313639958006598088026992341478204773282890741644932081705097199659880557036334962803821529242062011985083986833901058447406624168995278456417329713124028117643687068027895655271085841529603574073065412349528389061452612077936530276947793614238377650728642536320880638294790412052157777136625451489510000880068306175784980888769003888875986077428560128445025307280305800695575965669423328107621224660370903198122469200677811803263170042954804438591787386946763768057723228909272370344049572109313996469821636516732713355470882286252363626384870592787820043870397759481683749779397530324434935345936123840153440868194956943807606288941411602656689038295892161081048967092449271017875360665302519343948510164855701758201647671531129518300377093167021333437458281422823149984668641288088941762694220998708763481999741264286525015249276137122974579220630283912375307578633925669313505935119073280009474745685054914164341301033852292724822738050266692709799256163296390775023499678538619967289105792801247642665187672358659845877301222158258775130135288004520179647447477700583603056475871794921019355578703144969274520923953343184170668688371461112348340446011962450398331404219748461468523988987948712736435517187659921299407793758031120108782776168387283343702788729971955556658355002206553363143445495458925152451751400409669503526157202363604539064777604073619654169355877098200826422726567061431672489822239095647067015780884664446826415203050567957622308062835328369212143428152668512001272600885140487434549715720750490754048012335709092297849091584170343141886256630584324083480357920666604791997109577514456128543002515958970459540439290454707955628956503156578311431739838021254830884704162462648229504424701973875499910323964592014619613872982607416958917924477736361560918662064187724693625414106643361457251693967707770499269763316139348357456921788597931790869701536050491139744150916484652514733816485799958194374490308521667367922594687169378904099918020404573147580958473105278325109187156218130878836816554105371264388380879430065244023927064316836887933986138031479884104542033029081479882070210093222955516840297097555339250781144521694597364183699387263231692134638553370738815105667716787432708513645450226461845764662438590060936905457409774860546823298102552541882513302054028933517472170573985306245752156544701064145720907511154806512397751261887043258618663236864952278192700882033521083025888312511886202193984811872831566675554715596791292497980085976581921906883443483238669861589838985062432785338646193619371566414315008894721147927215925213295057733553709412636032008815588436081960278382630681248170976638695139563157298172691732729906060660847614807268872788197742304035650582314611172722941475598793516310884995462757911996488012731237787153133703128304151495685716914524972121602343054366604123425688100194211644746224439084584352)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [308312391481989175639514113,475123491568997776618757123,89892877894509108081998732162947393482430710946820,276871759855834540557343749,37192869922289237236745,34387757706632512019466,625363248862177752031207093051114491096197287082891502167722695702,3882326258719940343936451812382,30698553024673011178528,290177469963009358474124323,11062509097488693951017125307846814380531063845,33945143977044304174132,170161873984468820345710939664747961419,37634745028553745439840,3060255481682175350000681491553,170161873895337137517181594061725637765,4017553956854799544,170161873380352871657843452785860680898,37488324131594596031686,221259843537527143557635272,4594082886394813641,281713661888771788001647819,37783417916627104865484,37783417958408547638477,35126834603619243171022,31436639006588096060625,2387032527107626828289685724372,1604558904890050121407663054037,37634745028553745964246,2466253430016441439530350189785,19960278086147424687326398017051866,308303831273890294772243675,264782501767774642820324572,272039746358481350119562461,20041358196073042856597324762586334,309522645611327484350405857,309522645521233511772429538,308312390563164690628418787,259946208121428378947198182,279289021235282238562311399,264782796915679820830973160,454574999820965605759786217,2436495720228649453464509324522,2446459694656197445091262078187,3367343204443599790203704843500,1257893376615922043660958735601,1881896165367509749794790808818,170161387157184804202645089697783487731,2535609513437822187798076267764,3783298311641415384663353433333,3763488853161210071018967538935,10304702129925102784113584255573240,10304553583165017636569135665093881,10304702164990592434862950156377338,10385792154261403704605976006794491,10142403270453049909069244167625980,29856964834787577992600490628914429,10304702164991478743359784409111806,33832327020622881016240913838644479,1263270388335738587675477683756637178699008,20284846158609854566378692655389953,10304702164991035931339861804752130,84415876746671973370733302711711669507,84416120135610186781315010644698668292,85080896402689045958097187395152944389,166172810535768285987940306368754326790,85080734143412215417198796830121139464,169496691514600756586147933799960255753,84416120006802767036113277992681086218,252580904514281318110729845164036496651,1241490983080968519200789682732888321465612,14317775398827192630992840816747663542198672653,4610306373846310525070432073451192805895115215233413422350,1248192555934793988723529972610682611881254232887860495,696981374102595161235098419262841076456726,11107099728096437515142092564748812680227069210,5709671416650406791040807536877792238129650972,10884048715314325628350915348443376911242894624,305886274800611404637609249,2228535090779325331316591238435,2387032521352242677289356565796,1383067065512405376094352912951174004350246,309522350283243140362935591,473913974804977468530826536,2535607095586705494857716997417,170161711735169256069020851687478140204,308312981777799533271424434,2535609513881102575485661978035,1881890118967272017599482240436,1393962082455684564216410497210067815636405,37488323869906533653949,37488324114002409987520,37488252056408372059585,461847149182795861154799043,84415795537755828520043395090938600902,2268180609716298261414101786055,93546141148210782909695446269263880364375795310024,11419337386787721877345765774390791244581051851,10259567954076958505603397218032326321330068941,10304702164991035156725125017771470,309521759915322405422931408,25962752021863695295038106232692177,34536502762275232357842,274453169950472785764130260,156867889997223168094144632985731603926,296213834703536110908841432,1851340786573205404646491160354512563903962,2535607095586795531661597351387,1822466577016127052733388955100,281711742526668196734180829,2525695107773648283055474548190,308311653576219420471172576,309522645611314299606605281,37783489987422799666660,36601583168240442187239,2535609513438380704520614157800,1393966072005802158931327558630225126235629,285340734711847580704873966,299849025319003227543576047,36602663981590121455089,2030464684493664487332731297267,309522645611292308568743412,2436525943521749829174854393333,276871169560024181851692534,305885979580635433348996599,165508034357877941549259241934612733432,295005647258153567937764857,631635859755516942799583328910709858901498,383169560621908991149091840032848311675872798493056508,37634727007558166060541,25962752096817538851017276697386494,2386996251363792715008245800447]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4657632476385130233971780141888949083156740346663103365711898332122578417065492100386624484311922125856237798937633616043669278193051240205253223107743235608223189996355720519705318510614260122713612300653750891841024872491968945182148118424628911922578150642054058274684777030121332206616995390399673103800135597338607984184216855514949510408432354374383302018062843438321279182303231751207391257853366589387047543855195555974853435170501707105496307392824511997013221492130199026706983086107122725027928364757217545322102421921656041792518553152608856334407244139788604767508060010352498521987176314223454019484235646271739177682641899585839783022353111040598696987665856915929466271622237702709252490846394515373594351337690907286061678995202446451463231700983269019911528191307309030217437804830050392970939410014959832192833689892850240776027541824399496329008467852552871823612331212511489815903730196415444924749526580181858557339094087173475804720171023646741071275007692534050515534071567288183839165119174242137013259850425451371194494115183145958273866756806308177849037864192601489617142730343220488565158310973892546021143362108773730472939892397488274491009952720800668459620045707071789894622889865689145598504721851635552880265855598197785599309172057783781812491763041228390875290064561304382508474563906371571950128672529736912630669399742582055805144150924636306004976446786328253771223205351328283455696773868581896390934141115546859963546165176472566218197794845290562083000605095600602067814775296400427496773277200590343500354298383978089898083675402677906668016043933451827130417898623714905170644812032379912312484828503716730929518856696502130683055435761721899344350863909615357271330386714088805309628283637399699006921563439458602329298692691765962282688368629931061801126920687434930799821349440353725155288652890713080089061498865148475973350221682849190282397361217000589122574119970829799245704753679312133824302956720139056146199940098455930989508438120425409000308051734499487897472014276950779041780575385896480988531517593456017457539202442418732688278777271799329130721930147987497818554512630787803068159351677995416333755581463825271244590208331670604284334161905186119321746583414795063241847771304397325931811261953907311471991846683895961106963504023132847800570598937319700614683887433305246566588544040595601681751392776378487735879565251190948546901135008370216131614995322419423744194113584901491557844629773188907831754277431081235915061568499762032492951588467139886491673612007624337102882888276412756721797249905735687719457630628018141980404933709068313758010303155446924998804960199606440282632021608782217752579196246187027994123155085636276221362050518356450192605321426720809260181650242143689865482538647490125094145005228277395975399262372498674947987372239657501081521377589087197833017770561409952292710084079363497504966884750153993126837218188019073260163593721615425112382191976287396075915454385217781863810384088741604466118205309696198832683976376741935669830042407913521427317811811410615787461848698764705685032673707072150875327284387666436012163442351746132141129688086960206056251901370520767942065466803904887902072051024214619214566403690841810375602772247063872489158013224400881140886906399055554474096678598671897079775491618796295169050476021267352739621470337000908872084296954064240820198508735059429752892414840690093748826938325490446725596057288)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36601582976923270946305,37486918810581583502856,275666375792860923899846154,275668145167014355499392523,35420883269812655267341,163512407106055497606972960848680132110,2003751407858846420722367051300829188857361,26566049797667009371666,20203696714369596246749858442812949,308312981777786339131891222,291385954105731089848114713,170161387176995471165695958634994736668,309521760077484977357626909,2535592584787088904016773520926,170161387157173929478655217190117973536,696982702843971547809843369277776825294373,165507790493521178977739732640456384038,165508845664166816708965192033545100840,2535609513438434796092506742314,20771713132869729046109493878726192,3050356800613450073411470663218,3050424501049698372592063323700,74445774203719413442108641271005519415,276871759909884336914472504,301050276284162521898819129,25962752021863695240961919449341498,2238421687165529787589800861244,2416716485631804297076852039229,1388511583788788598091681290216610053627458,85080734143383198392956350007671037507,279811905220486822755186775288039218757,296214573077765996479422024,3842681952546502449131768651337,10973219025011673613057445697577682182549118538,6032620893468080045755205312399306940441433649414415457870,1388518230497150359338124037827282993126991,309521760077504764539870804,309521760167611957567561302,3723878398533368230394339827287,4169535603750789950874880581208,4278471909355921905637561998938,10973186357906720902171249620041992130758843995,13783254489453086831756966835369917469020561006,165507790830266260795410344103956586098,2495904748870627799805664829045,2347411190672011249870581931640,305885979634683029877071481,163513705180270131314024237252435713935,10973219025011673613057445697631738572217098128,1393966072005812017716664023347488868933529,10304583293725960377582953639682002,85080896392761338715544414417597964245,302259202175839142352953303,2693850619857224027070871642073,1393962083753917244847881826444122587537370,309521759915375181712629724,6277676489913423901880775907423785467013395661360183779293,14686178061553964918808936002232287,36601078573765005451233,3050406367162404153156858847202,1851340786573254927083765854024025227698147,301050571432061099081244644,301049538324314381729177573,29856974723800339592247008747102183,3723878398533872686337485447145,1328619227943643237373080599403359978266604,165508034338052766885824985508929740782,3783299521305122741461758975984,2436534410725430145571917635569,295010370147117773816504307,2535573241236033247210413989877,11419337386788614432134642272214211835917639674,19797969284462789789188843414659067,191033303629931729860304893,2218579583702166693220635779070,766340218976015458681873478444923814833268116811554815]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 13982931495169217448109810221651260770981913571643444887755707900291714112611698805582215849163406968427305621276283639724499125806213636613313327695339297214780359383252531060535998511742505869808271875082041070892688078997366624212628802961296853496712339865937387657443279979250483283745743337895328567387671178125340983185849011997949663196152640684293355230168861503859674300692880231951922429543042453527770123146705281406199256702906755714795909036161510811766144159563343074748157303562357323641586124437627842906417123639891567631545697226750184971535144732662641509459951082551610391236246061251729969951645001997043660464776058713777577536871812343083284423506314553258976104604089607817470961945267420857149190839028303056428962037915097601904042744317907569437861154693837111301782672805536576908812995269100069695964893854176514519584243974433399406589045379048983043082220701534456789716384508407623637767473208736710086773722069710627032797734832208413074980894404769960014458276786467271323739643473138854257989016130747776619949055125111347208516821756842848269018620362372523417719397051546732993859240092082116863456508803292441851680496178538597680359624079998476224310555476716721416967879127912743272877836342103573857937539578689045170976616856112547400036087724329079702783902910209751723583468201602417893983151857500602167073794653974200346117693623228346167251471148055942834747934274606735396539020560187265908603382131467453832141090838994731571562683035530503461235204821572819818266240788422371101504960417480938174447936687520067526549371601115974834349457111459964540848853384350368231036121252041157938699341101512412473533966421718049514154345163359586305474557901031990690832612538342145999300012636680252867565024611183753630068157159301585561570897297465626847710075343939518885233035204613368333668877894814325626824567406465947242596775960086393043695452318655564476293235888969216504178557349961309963307524928703080780157506965758114270571776627724309341250423565911795324111832583374500777008460516566379321586943831203490489366201121176278026934258074539098677342308712224524454775419625110508508563934577670566811716360380674827313970063401265335168972110175100227171054993785344254872402156473646888967882472290808262685106374996202814389193406448235107608849770386624595110164703594975005768475811229700568283767202168189838021141540291286045358615634683576509396210113165630787984608993748633820142845006909796035759585724027625899088640663350343468684639291866966362822028759094675084345623935972511436464587824023020122273777645515436011286388293116853920969631142117524526710707000820074061871503519996164205151554244774454736302713997555914126418418958574330986731093474974791522988258242212667007333333417105910094564509654561252372721080108751510528616492851227495073973267717965761292605203882974704515782458106269804453856890077844947853250336557246543065379572455750543694444537405974929670134121579651189134328958411134860207286530400553662602641457164837836491732772926380002197226816383095910191340825308561790)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723878398533530359980925165568,766338759660112519351085587502955462595044817503133699,2436495720228649482054496198662,284124281611710407660216328,1350402613011954167762217370892359016161291,849412585440368900802466848523251121004556,3892272080959114297225393610765,3852657999701982128428621635598,4011114324730510803615709536271,4040824896299801541337764732944,4011114335356952414740185751569,3852658010328423739553097850898,3892272091585555908349869826067,4050728405987642972412481511444,117292464925288271272839993879268486031638643548181,10225277227665946044080553315873211386386178031136381542422,33102437573460959558703639044169751,849415244220879029128342661379044401094680,33183567182852490835319899040194585,18243686587591431824131793075525755283320283163,849415245194553544443146553105021904560159,3825492039561880499453583271607204570624048721773595926562,165508845783010271029999256279255359524,6958524029490594052434101684971610074817699878,56377825827973983313959,299840317266700586930937897,24015492194255641885658020816920618,295005647258153567938289707,1388477019642038119039463061381837851861040,93547390251282081895628637830064141282427083300913,308312980876996044913451058,28558900526089675608296524681814068,6958491356401762521767549457091928376370995253,25962752096824622490822376517247032,297423351251339651318587450,19878583880573357099700322149081153,50222601286723538082250399494152719501619728005218580179066948,2416686261453242209030447603781,270822407724497255390912583,1257883702847407272653900193864,191033302783254999914651721,2466273990020326920764349259850,19960198792695831695346800077250635,2466271563903627561578576093260,309522645683327902709424205,2535609513881012426525422100558,162184315222353895374032518914072780879,1312271049091154754894178213048485594144849,84415876746691316183847136778507493460,365111831775401148487540822,156867484299476012066131989736880742488,1388477019642038132337647077142758773629017,766317930897634753646581978148451963354273220863598683,6958409683981727960515708263115870955171356776,275660765694750342608232555,696981374102753636903678039636835883819122,229723505226832825865707636,297428959638095574791594102,57004139619388215867265233885538153246183450091639,308312833789489389597859960,37635645818847963881594,2337458098201018016699395514501,2228560480287986919146734952592,3763492480381408787072150282387,90989449925066418131080693117398019130566799925398,217629671319180007539876009,81853548055924608972146806476300406804181565612218,304685908125993219816989024,304675872592813963555414370,304675872088281060769833315,304671740017608549830271332,1713508509565073753039227363694,51428270716537943585882664531560675392594736541189804433219952,17282643431280419404746526927561074,1023693656715189015171937434750988162310515,1023693657201986665999275604578154136346997,1393962082942531727809469247803142840394103,3644649027684030510063299109240,341061116316310036968494785137377035443868447208684204713172707760659394404749,1339504276001264583296413718627334721577359,51428123614922394595369916360926249105397298488252659976249746,748372517757466357411354815217098425220251324141937044,409778045060963271988668027367769073583557314018419510628475347367,10385831793732464303987615941829032,11107023490220844523708526930742678531662029228,745365112629422440009730565187676352694560011708015029,168832077873166113074428949717641896375,85080409585223917500359771730263810488,156867727846897155285223456461086925244,36749301304219057398205,15416453767772203485967539201745345,231611567839718433508978459704241440755111135305930500654956307083088756613598,93546631786383887004940292364098030049607359013343,51427902905619437663119853124866185881024420994072688248889824,231611567839718433508978459704241396131842666761744155921863786910732579119606,11062411072235805035104859775455154427975836155,3451238518799435020573337316620326049580505097917063509141863099408895]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3053848477246313225466537014562071744572788061329635249607190613587257278813350523760126913391088956502870952386494926703815106919733043818445164441051595820629980464885002613806914520534471805001597934139943208787186556585115221998246085920631702347192092615373029653468887369920515245589746541968645565792230192563925356476007103004177984285854583513567878035824106941714908924061469721045984687947032835586549316072277623419129380361101808534469839543942187516506445833276980314395068630341953081841266277027404975879318461958564037041982113922617097324088608861838878266703658007213665567713280663361950242394166995310623105054376022793464073031284287590398279054341718048398802405367603104409972883407482975775848148352972784755273363689288056467213276043306185539634122467152097388339025554193474305535027212082004782193467737434066632733831731019533502503707744692023740209350523016005452236662988061521499115717286848218175449368515877896332506280930398048861208187645236000730404324634045624759588783153796249929803358239879543420870617933397028005795676983188573156511419314317906928537993185751983146376620034528959002843456805832834966183484433559624479401267002477221544490801400023064697208835176615672918628739974339676364685987315597790566044444844574544071079848770522985876261546140907799657661589379505704984902694702719164346095712838809714971031207570340515437173753378175291224990604960347872492923311158755392149430623653192238413442702282617062884447861579918228695865377638964664428343369788931418986840193455520064863876206745997107866640764842247241986643368607567279176919123283741279906203321169357225164820317538053540371957076729266865742829518709826913110957431454243689611858640030221830716613905840678311613833088077971569509099245567471279669658329353740337992879219012720577764338245248321983565132649365417150319536127027148644408904480717834243153926896200740247794457249121256297267742736685923277500055296978983092476941123923652414806083511552086764925292989284612577724583161900080205676224984664588452673986109441751987333739141052709264406533145500625679476611260656373797716740781500029371067230524516983939669150536102006597037360338201262354033358250941979049638336202710944171013599062562573565592591050831047553407181459867860485204556937680626564070824279192725141936106466127342367880900839027167810381435587696907935399300799792509624275775472922639759323091200990357374388061536344344776786750004281545553344450628303450838043898234185877737619399174972047320710566033331145099288519927532954302185834423973287311388296056459076162998342830668706195439884964230486033642945016029429758119814566158151301401183878641868051075232546317298124792596909632122195987129900189681199751671960214990182116235110677392737589400240052465174153603583502113985227685812065032304466381815959274503556090486096737720659947546191041054257893202594346385784176438511188537828635826329370705017628169650306076247906586685294845904624205753043228716365028741491111211946815495444527464889791200026650352160532606627523050124735052943906592299626330364543505307357674420687139645723791269235617603751702887365255359265494205776945695820267878120319473324642248899086895325375078727460401740352477702444577740586697959742930699105875895007574997578937107486864022731102)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [421297380602834433336277836798904200415290965618217539826407580437,170161386562903465876805132613726380827,217629671319180007539876636,562781539776297100943565403614263385664717637150450470,10304672454430092307594128318243623,301050276284162521898296104,85080896432389933723555995882995458865,421297380602834433336277836798903794737336340748004651338237354936,6277847120962875557197273803707522655505568186234982769595,8386098441127740464760071155112316045592634309,20121943073167861416947005238059988,3451291182177275204898216669704087654126386987721993847052302984029183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 26758121285808484962956562556747833255572675295798796319349382844820423458062586958868604896635987736366179539196608620383284923002558323558919286756992410912017964946853305238304414859141528391041818973981157790001588742035276634779872278598045470810920153917871275806827924767492275712531084404102023102155586239258554505737530154400921604353862334125360746054077898323313517281625014656098586219124004371525950136098778623425498523651794773683663758972673521543490570664233329192100676321186687609067973563687392736946801774048316729813945243803196590261559059606935394416351304254520407951038007584113665395504083537831723009599810759065209358848068627998917056095195851322392404946100868767267108315304766925065056173221684142839123106905674922047563718650283926811071647412640921801244491766762262877857963271347473641590174925588662387013930466207051368350606915007948525422919149017005164802705387685893403914718642371211853812708708438072254599947667999372480453684572960209995699453531722156359347990395532418294054113989283474204390131391773909127404469602744308898844882647430136641178526415219138928236817644745402233379114107963881456430929668838995643711810329868401635882339526737840536874068853969459985289657425325523613727801570652770798375713120637734480377157571729070223559745853838561485219450962786753567932063057645630458840072608391497499291677754510500572231447925403078723800730388647018957598098460374849802704081847363751355402368928348858003132684207311330476711090279592313591284420476280207531477237168186758255522132421142599376207771914962952620536448375233061434195591913833537488787986827128618710484207636598389583369693162973427438988693852646499968705415341860127256372238739909986227089117956617306256572360939156352388323128963469918266945669843416799026283232824378286212634116598210661269991662361557650649186290635345905097781320767583433609137534197533680977077093438735039549690695757913141696960893571623370031567867109726592659667366892554947895173832061774225959611769880217659653942596386684208066258125496530042929401426305765452030818779581361543365405406722112394676701913412349241774245817631309480199048058062882991491968062871774527565858047541734094794613464807964366494363846876135636415340898662024435303564800406206658272174424457625023888841986654407989680297379359900485476076524956355714600683597832885971225352873859633492910506123791594763848306634919128339816308109027938919828272650054174341350451954210975778799796652166673531635118324121621426370915063921447185550845643197805637816089064464275677276605756791032085518722805641216348279337466958820123887820315461824750269303061856735394886051757349800171460278843628617195033561119305254930251946684687578971150805563439479184970737608528151848598739081769318923674345419254447961423106393917963047193930112012877598562174759358003332732332832383369415576010960)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6277820178908622761611310195906516831178639966388641211439,6277808190210513324805906787933079455929435015438184359110,1634276720863646549063301473481,217629671319180007539877072,304675872664741814146573532,4107678717906167022,32322082735325394740465,28272869498271855453200719982818607975136520352797378817804044675801031973,170161387127454900003960326240766666025,20771653640420629622718620347802943,421299188408134224700337826957422825193039845286919746815433516393,1393962083348110575891291365071867763107182,421299188408134224700337821506258408741772454439528417139276785008,81853548055940559951792224794329237891191629817205,1257898209219372878658545165713,33650104151658132120979,275658109363592732242486682,11419337386788614382557800826826622598156002720,231612230528687485405279932516805787241145567099750563252353947940840711005682,93547211872572329590187432544410627039243044529653,721430100448675042345949291477957818280363690453509626,539843014371598429609754116571643831110568461111723087720485866405660552274683759536645285732300012529149,10884005150531377914297896395325371404881405439]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1235732030142817316182951105413513709848274020453586388631379522538635052151697650004538172040856794653354903929336922708545560034518486797126711610423247691209032055957396349665628380895968468909285969049970767035417413080252797837246947396143018797809051972707949591050894923033642966672707989179379146303485536060062058027785116204435894448413947525233679215757432747193085719416358366826881705938490688663306893622655033481908416842648656203851775370623140111196846999132632667604770549362620482334737003002749547432059371187111615447246965405142581135865727691432349682984891565788205300675313143493685895160663639942662255074594332359442163079451236943034426486322779055912904704441567379710283798286632758804798992918154532439601630121973260136005573558245169039131409171152330146677163039719218861215683132287401802492422248478524808865539746237779908230089603000379042031776054906478072238732461105639896005362601711049822995162754936563259432064926282570264835643440150240619756440668259204906160660614376946912556593031328074292921468779781373390057315651479709376352720679380381679001827012566615506294362888061793842126935502877589107788394582928211585082300618332111298615978797524607054116510268762183944807482416585573733200326598833611788649103493025660778596976588494396792252977122787811659780268470607156047575635616970120684676758028480301413074100621896290230719735481331802398898548502556708467270919857698792116378431645692731176993000497026053241159409593186120985415668710177370905108163812276509386708746378134346929822244348433278339900610924687177780692239546920950733991497992521557623238119331051751300148211550229785194724916867758529146020310233862898554732147960774857137104253999838357466742264523745510579196269065064103312771215568267822191805066852955041732273034082148687918488204094452738348153629137455026943627818396967743794344685222984876968702955912335057635246468696176351503432860625165640442756689763613786849629131168687963712443194714220999234392101543739336958241524157187752315857208020135923815484778501031752009105369298933485785604610533931616520312692076751536086631878394967010816467421327177387078680153084789984454377011830737707721686954439183400429230318314406428562361396318376563808588155378106716578006012272597955618772392630488614059890156279999274090350418415661186459435640869193284448565897238769656616438538251565067602742246495546917938953779604687325706171656347892675027161985574761880908281744284792174458635345986927489900930986127408733188852053885892788962555531557347701897975403250266762805074766005350053329975945295555919054458476205371133626780039112743541282095663293737508667138341900930586461688135232817938802918717669962901783622313996895779259675483986893822666404145445981450170954907202762604921861295025162590783987438619154507924775342124886983865723489409758714641563860256663243319043035084265927783818150514774275802381948123598796271002241991376)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277847117306802044813898526225353457707258264537273345771,1248202786580315679209051918441554124314705799506241260,160191122354913103394209757267808364275,1393958760278249887178221021078019966641909,15254224201504966097470271701952246,210376115320593132181923587,2292293568228452359866552583058230631868246,6958491358395361057160304187082307336793106324,421296576054923470084587430481900581304890077047130417688652687253,7552605003298996148501587611277978923784805389357117810584,297423793973223808626894745,421296576054923470084587468594856040290468753137483978935259506588,421296576054923470084587425028077870903383340672799897929460361122,6277808190210513324805906787933079464046146523058462926755,1350403942564537838235371818403174439135207,1897367392159724108451055473213432135432823569158901734763209999620295899296311276,2431236798663127803027981365497167408490215407795998410340529458714017245571265948379657138286281034949226085145996306431]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5317841233509486523036250137948654246243888247102309644471727949638992154760619096253588452826872906625919287156318187795687932739134564997348903222905113806148589639064786594769667010580332271632493622013133405037490893253943525261718054248007725420663610692125073853696181996497951622620303541000439669192716125348625327974758833535064172759113503033678566523939208426469679713052021110167721428030959642416188436183067482976762278056336565075410419356638175639072472153857232386443793076629430846067688001367947533451164857741152591238464307244864677159737750769029160700381095263640323161731375215947755250361450837388746341624483619799986624155020313275080950293497735679458805270336022028646848051566502752586026815725002354597805120763985907038376822733483805542790375613797999106771800056595455558834615098809718278089877628778144633435631080991132035225724046671413499539096761855888314088975296699649940440458296679985410856900387608640969837903518383290545931702452942827924870048138635246669155863672291991580016304518146394021739191269133428062750029603690777691122043429233767235058470926253503832336053563858593875889125064369236668266265841226804371084891979149416251613458876674757018189354605888457352961175876760045229943237288550331107833561920754079772880480942517260724446589944217054634708703862314182290972047859048827598662775548595636529583439047148026174725240291741417085731941313460431186904049885292462867785096203232239436475893926502685921705129943051615109227375864563399437807033120758607645196255827104003564717570291607269215993229735227570248750005346436433025086822380913670526290672260630016826714389116012602063019382203843441535896348227167363312806757654334508734205280236495383650983909124928800739358123185895534969592778397419298245983896630215301927969653961210795649693501883163255082993170856343472233673141051215774944729141308127037454313430575401671516658939194832492054811101336311169418636802273780505318210995179013449035271768895151346314681946093756178038433880356578417851855446192718386153555773506210728153259468716423204923844964082867005597240156349266138361244729699189911786998951421935886266574171959566977199867046554275615246730129151089277475252884623731632158168759748300756401894734731521729736786202986650745719440295340330373820826133641234582520537509829952922077448066996275112902238232431454980305777232039108102801644579311296641985233645806927124291458078414503199527957456629244489287035567072390478175090901286550328174570927043802279883491387590501217359794821463874317857782832532370705305137862561603649477572265177137535609328876392835696338013462280102975291024886580016218181288817822848412270535103393424039105443661774996999211199008726819821895800679434868892325459162075539223579822840198016214925601302205565150758037418317044518089)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [162183666145628870042725544627421128872,766334007594056802344471043448862238272607522174937363,37783526016212301490453,2535602251027890870688748022038,2535592584787088897419703757079,2387027685648892163385697052953,11419370059878176119613181171605585470128269594,152368504221229941309698719303516429405370747922715,921948852941771990783885206435488008131082279213803804,766340219555856612580091166349236081022887578745841949,766340221161510266874296032539807796653569607176431902,766340220626292382109561077142950558110008931032901919,766340220893901324491928554841379177381789269104666912,33207976850400554952993,31731696813386354174242,305885979580635435764918563,766340218976015458681873409105766240875252150485002532,309522645052762382226630950,272037974948632716422621479,372358007833314454061361448,20771653705709708188312404438690089,1257880076069948437562737535274,1257883702847082958498436786476,169496042942964940166221211497315313965,170161874024146974818928713785924266286,1881891329073755308344841185583,10304672454427731124352693495114032,10304702149267915897954249730959665,1355841817540865734381934938523191705741618,20203696703488673520364641367894323,10304702155317857712344025053407540,71786750255154611560057517348058442037,84415389889574636852173257515528235318,466979008735581115655954979302716304633681298799667511,736403917659438176521336197250976765619235127888324920,20771653702081896955120884990748985,276871759963927531099924795,2466261898843615266239899642173,10385831803403871311273408169552191,37192960029470453770565,256315298033210503748823366,29856974723800044444341829394278729,33060384707480843725130,270825948634668285612566859,37488252056408374028621,20447046011898444968406301624445266,2387034943335700335698604075348,20284756965271809218648416914844054,6277865060162225144900260010985581451147772798399157250481,6277676489913423901880776313101726795470390148011001784756,6958447802918307437370203529830940570388998581,155536227834967902260212982032114788794,6277823155987279593251789193665766479522137562756085066176,696982703330828668123036808334367241251266,127330170322956611013905614622692407780421345605821182038501702085820846545265183284832767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 100033748444715014901724735768235404583769210300535682986014462589872121144485194630390131108739600324287605905242093258799009540640784300629463774340373441333833557836272253798249302171980865569732151802098161812085952434018785397698526923062749865967400343244576352816133413599835980998898102375585223760119490380822190566524141690633952282797277269330301077979366836113922917866598100362082754843142426000878368020841476904174302380390499252705862748330007017454227240232675826321152064848974755061993131854584203451446025157015743469396820702029038247339313580328421398910480836203594682546999379487536080647957164189726219706511792385070690302872739748505504059053777360441520940872038125243230104301043323215591335247810025241510810401677155715371278340877888819346094748257512721827132994343029312182561804341591366654603162931814581930654222839017459451958073590890110152289173850294996239870528967204275972136722327069119723119161170467801624625304331346441932241827519546091862224599480116512549741578014635066847745674320640853641146575371853330431857068805382969462468045653512978560049276471307599601565738761823473335580377539887983106476955995258509512099009388484987321192520400672771815908570451967296098020280910659680045078889494299763317316883627430379632205765151363803353330034740123472190335832282686683331838287222163516193093797874366050323830659089457877539023435396205795780912682809969666444945493849855500782619291865789073313173618484008852139995092810698927406764588172547123209825526415704417143896242524252608287045350405932537505210147150234197584819626695325122034793301368988858180421454678179851084272153915944578015432512429065259148533631384389664627646331048794117487600290070368267145846912354684773393378224344111567561522864896916945118673530754454563419483748026115835258108947129654129868846736882225782432592021854408295615173485840593564558803667865159094084925536848711107288157458453649317348779421731205405911282807825306610625128820537206589320657616033366668133905486208261104900467264157985120531737065148770370742332076454487860878847543836889380765382418997170355657540080602565586007727711531129863566873276566844148809588055307887740094708330603497605008396469306439300572743566614618250410919075786393161329851756749704418275281096047635778007700979209228193958226536433969745059511852489679988628799402356624169190739766658209440470687345713172431059458660807065475848100530999996370162361414650269583645091084835666162667379638287323279905190612321462748612511992102151013396856139711106978081849318101441006324063244118403632168332694340722535847336139918743032991713666420898992243074707105042798328481115335700849913473328197223262665904788558617165181487757551196575499938036296848460680742781899551964007962932267924509588572826886758038875721487108951175846197679724795873337126599235635485257181879146967482106749509797676658135284906252128065207002379163267570253765786782904211519992655018733431578282183534035615688044255731821647932452072)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309522350427358332196891220,3179184782133839194698481936981,2297839180797813478421978196572,309521760131525973862296172,20203617475326897377929993556732528,3783299521305122776650426034802,309522645683363088960825972,3723878398533872699523302992509,84416119897888222538150001747999337088,166173459780906356629642006788687604356,191033303774046917936163463,20689919883639631350576830294665864,2476164204180808097878546819726,11151712103540825691087999020226725076443999090,31140950614475461438323,766340951912530382145509490787011340380304040008756142,309522645521136743473458095,2069065681615862216261681366424210197326768,19797890041791246993900453969013681,696982703249649497591336151901919766653874,279289906697023172663290804,301050276248127125394172853,37783526022810445786039,37783417923224175553467,30992789678531565876365894257454012,18824057038719933631408865756588989,84415795567535306352132763886609214399,46408252830416905764208795625849718115499338050513,3825492040294727893071331600069589527276501608139709426658,10304702164988673973479291074096099,6958513131149282848250985324139248681258003429,1388518230497209830032462206716756895017958,11419337388782212581284063215409148429717089256,34156647478486546852604745595628521,93547390213170456800483529922166185250069043620842,37634745028553745443819,308312390509119293929663468,11419027014041464830128130486648052845084814317,93547390011720637046127104576305690805053416156142,276871759891869937062161392,20689919883639926498482009647492081,276870726549887625942936562,218839925862963826614217715,19148456740462296726808675782372340,19148456740461411283093137723894773,291377245927299041492610038,218839925989115193715469303,276868365204466027000114168,291386101679529702525381625,291377246161510411371686906,291377246269596802428578811,284125167019377330106543100,291386101247184138297814013,291386101787616093582273534,20689919883639188628719061265427455]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3877035737317647759945687515050000675732311376471927910425294443990858820782505198120237134666380090035871454682121410645089235880485660996524299744717226203836551260873760378822090832807088681664015155291822038003793205766768276585445075148736629611689461633211577821812451771919107177395795215068694847646589942128711759920174101360834173873393626334295017333299315443869718726090051392427821130433236788887873323455021240528120005975181233682044109932676963466628193842124772926023612299332987978705785778008871475816712234195105650423536568959497136592950577883612678833257599349968273247525966282922889978154837498944373025287746832494029101972233497007969326510858473724538717562824049505490459351019178821928160434953550213527164363252748459691432757891077231167725777218152898015043425074774437780157725693680635697907040931189932282345961661933859752171883171767426996009466125056864927374416015759803467583888921131413533058845240306923365388693836152720838750747361172391038928379699918373042584866295317387966011084066056829759996657843720616168369216803254015605781110428817725431376103316279479653797840281087544846438027484083309731377067802139734964599946949772602505706377186220420544568256608555104720815438593386831185171279872105101064258465620486930951491927115953494418251641390798707743160960700802250006715648626963739660430736606272688185966922536370575937962368328703561888732005584178093478083434741360768037677330705279378319455060467217543327189626321323942839759469724840326064185402088052499575056088314931605728913937996677457807449834574123506058155090426294907085531738342095411760410981191713698522185179674088932194108847448987025770796255237181730615312553743304893427347611029055200323035122441136151524702549186979620199283551259209526678605117509397054375966847320557446254811594381182801271766013713908971424303392688032969873867343723042191748618705127617906600361812558118951861600408808040799482582335420050295497117520470245517724186702132871997386358038394166665868965310646553383604533597361920455149165572847128034640295243894080833009852363097545706751941058716613962808124752484823131005051342396852349737984280241203412560506199327442747210618200125590263783011069660089367956150642543686131699257133902887407580728301404071348172787324857737227173729401325018314907324812755624842656699263435323965057805104594162192817490348358265603620046730121076177722960604444386847612416481694581834173644644617997576374474051304898988642337019449960443089945562625198481373594394013423649224311530648335328993010215331854157513771813909363607612359652380600768048887888133390601125465181516194584483915113486133790321433712783120697647840153142173156106839369946371633398501277934770199114122677563876248517250953079563858056882963437508318473690513253769324080599678178443319448550282398983253069961756274881316387229868432851866060456815376325938908364596267005558619449585861365234634195798830476579620362562222118981400934010573070932025315572686713183633837575929168862587913012740206667114238639793240058745265581058105810688814682333977657158860753017981923615476012398692167468028)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [226094956790444053603691521,226094366350518506822183938,93547390278504671249303714907134109876968540220419,247852817170000828301192196,276868365330617394101365767,165507466024506886329406456891473538057,494473682371538448780766223,4050728415875548197670886124561,2268127411224184533964024589331,18580549284859857284195152294718484,18580549281233080221685624165248021,19878623499493859681524119596051478,20527660603183640312168582646475799,20527660606810713135090431637203992,20284271691566893090003064621771801,93547390011720637046127104574977525231746328439834,2387034943335394071105084730396,154205377038414166710456930107738958878,20689919883639188628719061265427488,18580549280024154005747630712171553,12657233855728945638843095019826211,12657273474646496777626333840223268,493264757849096867300650023,4040824899104121039880813685805,12657273474646496345280767196277806,103690088234701664036984491982849977399,103688871290144790111236274634217106490,103688952370260766705426626351935138875,57004228925830801811006876685627080265684428041277,57004273538212893799881506151097591940427826474047,103689925836745323293311094209580510273,2416734624242149630103517408323,11240599273716635861773863189355546196117957703,103688059845187285230020964823627213896,12657273481902561029092044146879561,103688871270337749187594351446072372299,270822703088575216857525349,170161387127408960675096847577988869232,154205377107742435687897043001334967410,19797493857452180176906481600179316,309521760167592153471822966,2495965203722267075880380411002,2466261898843615248641539583099,37634672962161467305084,276876482852898336198143101,301058836402119036642307198,284125610047548080298372223,3486192698523052831414101716096,10304662541237634246401288803167361,1393962083591578683029113396458786908941442,1388504933511168397758999647921365987503240,301058836456188620181384329,1285061754857093722194208719383878372830348,466978643360101000874349046456326874928400650610715825,84415876746694950044855696171990297778,212686864563107391414068152513990536371,57004273538212893556938248112494554202790798699701,3783299521305122719464814521532,59460533084716468499094977858665441810353019211620754162592959,33945864616753132088514,276870726549887653323353284,36750364191107796839622,1143442349216447476315107234098454586197524804849773768,36454369571815103016138,34536232493501968690385,218839925862992413916540116,20771713123198322489190257431293151,291386101481371318921080033,1393956765138023519500501265801823294074084,301058098604442262080204006,25962128094038380723412692691299561,93547390153280760222398360352612254342077838404844,766340221295494409813751187732147635899808747912834287,57451860508437720357186350949045478450300972969579536705989875,6958529483311032249561914793942660736839724276,36749301304219056876790,20203726411631174452468216467696889,301056917940763950630972669,1792736673555257954053372390655,170161387176995478250344712982487772417,20771653702081897495618810972876038,162181069709962450385857238672522226951,291385511113531983544593679,291386101679666072031997201,32470161148235592412435,10527149665894360944619353851074914579057618198,20771653709336484908436209896664343,297423793991242603572079896,301056475146855184633572633,2525680601992122576208523046170,257525109368818199826410780,231612230528694076463639235821568825111836111195612547473801663369918444088622,153830005858558188855064876235695138829501859540286,1125538955407991090538326908843219766863535764618751296,20203142053151990918121927513877827,162181069709961241460037639436510309701,2416734624242149627904492612938,2109668666425429129693687065931,20203429250403631158621121228451148,170161386592614026819600209407701298509,30830530399284500495442688662482254,256315298033360053704994128,11419337386787721590118290250880241967834213742,6277862087835634368983434092277814803422565801169798442358,170161387127459741757428512356872105337,6277847119135150962439366616662840196963830228135724330366,25962742190879372964783418978610560,170161873984532899021816558618147696008,31338038382424380980788617032352592566757361675715232171339161,170161387127454905317163005244913626530,35450820520069784995329456636011754838458376486068655052042093899658341815,20771653705711036353817541805485500,766338759660052605061112084372148880871272901960936909,20771653702081897045137893366836686,57004228925817505717906499602666406821731595234778,4697654129618888755239692144378472500852623404156541990115525949558477791414206412931436386251304716137704950,28272909946426007683281719395899085411358173278257090595631031402520948223]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3494458272445681577937357938913528121655742900345170943157231824701285918688656975436620921802300021152709653134004961191799669686522681899343366166911828640140575936400282211533510556183739670515541316838095912858811423776659165438316209136961281572764078525230514574686458873979570070953065865246526321600458286153292295088470509944710464816507684465825786809607785318494329560329855903431640386714890302119360302914162670975993804101232848215972483652609684111480978789251089329898778882832001901455496550685240801184953429770184483171811645950476779695980495371755074842541846710918920050688167136641434371408459690032577778229884225506021819515837847927328611867031300209646249227728194717324590221754973150043581736054584086228857614621642516353014878892085921496530273096100842005204403830963961499295748871967127735599842393311930436017827632851079521175061894695578884818020196035886929798193093249985123865770396726540843936265380934940927048541476235661171102073732372211620119959230913110086917936869602387228388453929614835340166289969613889297051679672404925768434515603779609913872128354386326401840188478243653143326567824323192765485412184617126103217539538658356792868073458812086146795256096295506174096510545306477813210741295733802545490238810440905830533291498455663568371053547206607669233975224024583092093313707732842107968013777439179427066240994211393439338982440587298460102707431551755969123019925418495802946967763309940301659636420445233397548416859631138093309107093318613648798589465031828503502825903438952844329156559609756391000801523384335908361128757180563949102262849930939989258625622167956062503160557154377902189900943922383800201176190461713572898667133698908336338917252542240818477311272853779469420530882913898156343127562052563622114434475962640823214796663095613110389434321213174903939308848224566570335739635809716040274895620466836353912286981984910403725267942250391037300412065355457051222995609672930949753272279296523477941146998259675736918747884701832118671969641807728178648380761977860425810793379802160611551508359127134398005778206989167237664487112448450922236696328850309029888165971658233766499580153373800188187771998889798967839613896351039819201898410028971245661796776390306208184246503488265355118322557169357824667825156543667552095692355392414954773571280768881672235511290646835393244681590965444564693177025089139577907644291367111118003172792014946739060802694092915823981173131101014368100871087097083796309621524731322705658260097698774648001551783926953980694189784317073352848386174082503352288420329972229234511514981360026603165881558960465743889291194239182925964280431617219210441781651739571189255171598005002345574450786893800197419370928557362353132025478991949976957062175481321438781748192116042302260579675810243877760750293055470386858710167642160405373110558444462148297944589111945953371799759954720950107291732197780896492034130443075367698130576782862182931365623292901200316282468779450140842631206372559675081925096006178868945776242923258392348505171328984004702179700842828608522321095152211621617804961768813916480527742082047073414713649201859951644555318833655854058680763456640587749006667662377149108274358154280644757214477755920544529011319523457970304568685317716063247548188828504805789622528858595121044807915066431883211589996842902509335883644233930592699169734858941732261927722629089065431088451904332442302118465894571699598171148669028926)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [849429202413077345224057924268376690142737,3763492480381408793662777601721,2416744297419774144188091248314,19797969284462788654158547717598913,153836785437549695249020813357709034418338196762307,2525699944805182400079638376134,19311191453972049745166629358939850,20771524945434970015690831451533003,214002894220727439735008972,286549216494302620199825101,214004812880269489132678862,301056917940636395470991055,308311358410126099634597584,308311358338068505596669650,93547390011720637046127104576748412662822445395667,766338758946249089618397888305273863458439741320343252,272039155179947862596136661,288958509042536836466880214,25679903520584933617367,766340951377111047561020178964808684064156117267001050,20771713057915590144005162836831963,170161873380352871658059684954218835676,286547593180824133759282909,231612230528689139146375638446364346799826030233473240262727382673479378546398,301056917670420417828761311,281711299840839214254927584,154205377038402077009178565509005586145,162184964378319172034015058672116182757,297422760919493896913399528,628659079673763162633834248751207851000522055731429311174516027124,6958524038797705299195175376663428960340193015,36750094003724708785912,680645826161777091258467349897190781005562,190101509330620783361684669043871067899,20771653705709264727734553343307577,93547211605759048801142002520640975755605527375712,670544265674134398031569930539072073547965592272514923,218839483141150066235813740,2079954714274128687559286910703878406123375,103688384413259752677684524388415254384,170161873984468820345710900052260433783,212690597150457899666457950323970420601,93547479318149929249745818587587388903165822644093,736403550098517699391115895609134915216571257987149719,93547479323594447120480834003001382622074114027452,766340949726834124133332471334103260345976847472668644,28272990808165459691237812228124740378604409271872550713668676976382980094,15543241090882133599315628041095417770909019155520153951942442148668997464036580667391]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 178433667561439033453745530600431916440939264474473438546277903012542016750353047115814622458669313144354268102072048108478102835886533452122234233695110447544982260658686370067252190671489885179787646862141765491219696849400833259240723209124519821290809446932833623849979202611914098297416003107091441121694796037620069346736871186686702587170326988141604181350986969179017079323994071886485893915166757431854249840726068454314280810220398783674598526573170187251351515835645823722905234089539258577593460817082589950667382173645737251072639555042990988350962569382831655390396068459636039589929416792435804325144364188073243851833807669561651860879337321566695934501393026643444804784310189651210823927451502033878727453561565641710191789837256829649010750795717688436530008963264244694318380601066830792283159852601731393616191565405712221687604737247537855689761949130210422611140553921007096426354852502779008256933497974591132248040784308822624325258212682705003608308460560066455777640880334463973291627132880461720956468469941174139459881012265457218682598877051357729901623041105911789091609642594064531295691313568911256822901898691621245537445982672589361673874412019616434290006056175834390001153046031376856330243616264219571905898821507565241111767000179716357345618371072675386849537760521095764212373311563543259579884560801444680033302000907816612682544441988313530867920987921423528801288081932913628487305393752064834209725708407209391327572192375446322419105586172171267407383201140665947187868663345522512170111116347349902888860951461140850764754139850720358566439234454861231721504701328437656216640469454731462717604822877247965782130785353237234057515976841291938142911310766566281419441573133901056718943585663631315572883085795686842176977734839017231228424355466229126541063825848760816251123968450811264449001069150826767987681322334049564267533399961315161705025739975496998140880938695721745429115622143998286905678105214727081453933816150504832372714869914229235978920901583984275893362066565447362705779464543701057106411773023186414043141083606997882879181562066570612187440943585745611966430370791735195671718630115545629716729726758087302044855192158373713263938799998155465952153317538409817813952904820025783689073825882885567283419782430969698388092230510280433744030148704895915389877821207346432447168152697406625457159932218953909465887923879237305574533787659276782102688302253471102368988043886171213709169070216845683972052453738035858670054500177435723727235820094290671161444692791142866942438898351497028189179161365115283480280823633653372475960479205800593324639539671062187522242482501392609465699971968485783673493267596239317603762851112829679604617174223635039416119762624222427376309290326607142619568313569344388919281033244745551613691802585424190759896486540722369292053708993709312430150393799441220137600388990473132415734918235816235394966384639377345087394345676634199486377183459556449745130833910191816678270830277392248104568008996307567164464404373636263990900282848733137241074107531502877320420)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93547479546819679820616466034975125097314060742734,11419370021325858296950643397544573873972719750,11419027014041464830124499281970631267268309128,93544669299027679888379824373133266943903682932873,5709682301696273456530777796160423772669620386,93547167004268651739895689212629494234710480400764,93544669299027679888379895706988126192887588073951,421300191665523052812707301864711672943920369096485102239714521599]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7375149717505460298063563502094064422693713048116594290172001249660753867426771322264242033211108854028290156811481891412282314231182252837526965653389314436906772131783027737008439915402341939018390959605838903381679318525268319627902248736557117122033097012022141852818120202807799079586874564571097543667177864691141332110837068543075161030032046480147508665862228007828701768122809154774719799696132199425291974132355868585339464042933913480574996797354846662986071492387086662336023625118918795408167789610243637736640383501178905234514246162819805202634400602170166795963472540548366644099002718999782585409509693907348276832830974560475417130058769268548396837152219814882189402612784604098968766243223592694221353467773319731026487185581038379996748199372637345038459902286685647274763829292981121440841523041802972197992848747722822805928435990837849772416002638054357196409357335683360489526495084188618869474345999593682577805361835008575342616217996527642144862151474222370402719243142593032973574898375731821113655837397234040693641724455864837127551822385565761007815306686920747936580191849238694985634827107610024985289924564680651105423674721996397715466013623847950192736549153949624384500947117672216546700955227035376528167197167747810822886438177940044578730470977989340346990837130063542461576325864453519326236202762056512394505383001159840534244772273888826632731624195604555471587932362213515456913054618029259166416297418270582667620236802301210147185391515544936388186058432237073960740638168469828369426752224713590177764654774643091780908968488529980498462807016034924969175324374451268467023174724103519839201846716480389827711847769367296509613536383396452188795016040309616846026786635044685170338305870053101566493945754891653247315177981350052070990369861796683816605434836799893374157583440915399462519324044805479151602723737794955516514727339173079228691506239380155661123524416363788382912825111847188089753795323515216796365662408588973671602351000580485778587309799729433029020683459539785244282691255707002684321868598761584694113298541577242752545599015992295828706264365263409552979821048234727550226708475000801789041193919831986895825162218009839686834458794292579641997772945183587961941052093988898172495751350818727320543071640740588117263004685928707777574712243921648544879961976759930721112204607237940062904202136746513378740817743620770628107758481176819513150700530045978239957348107040280397581236763390132219488270547893582771027674210738026328863073112063942552700377843562978696880481248288909802978421288459438463757018000513066835122873527194995595853796505288455907408588022882926978232242748809831066763251983444032410692240961380391064842897463403396123895166556606348494416057033455894170166246938444575135679863781822330744840)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93544669299027679888379901744681032321536556413449,93544669299027679888379895705217238761811471118931,93546141169989519331231178569588952410081205301891,93544669299027679888379824372838281174910669566629,93544669299027679888379896908977753863019857589148,93544669299027679888379824371657617496599220335517,51426725805370768604076617889704693890326454521864441541047215,51428221532991640678579450571074090662523462903437916652843999,1307904423212667705722027510325976369224998596933575938963230754282873740604644500307272676351]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7819881593257371965686834664981583105625928724327332456851476946095868127443801808955979183288972319503575222356775901823713188359375371101719219861047845685458401147206703490446934706183513557315696667014860320316773687428839064085277592271962903841238041489192664089618227961807920175587331025121883603286832609530107351731628403264929599587596898974754716025832026595761528835363240491173371839935589338539019293858901288078511554299182785106401954351309452004384067699621840321725035964093665499296714653831154720953775931907583687331186893437437324176524391323837632297748793480480337591924031442352486512336155037326175470515786404071764879073762211155920383212670345228065647899617071430315398775943582787815623382155936169515198874375892353035859836664553578543199822497650994476261595144724787568740762560123773452729868168242562809744101998418182296224682554851867399516245408039460161335711124535258975392811233318122096208848042690292117822064174421419808206650242354727252225110954111671367018792142209097515985460671347341126409552964199816221204812248874934375584008829001971994708838769084389267136484019342143700681806153036190887145237569064967523822167286450782198372462833679499856358200128759855123878846154599509183229519878583124522455399163812919982406593051891971533298660386042428664134121247599677025585023651212650460785616583870031758105972215071656089084656870589090151253451591997164844872131928051763978076799812464018923850881572672885014216749796259724867318552551759469670758982320076038558919478360454320241552547581311466580352234211973288169633975241724782449579045987303921802906021799481232327694382775844469906994903621291816830021544652843132754531170895076679187277346584800881706612997220042256419577327203243763727603973695255803960533960475006922821381733746036556579741316132743383141368517093777011707560577122069544962443254487989865961103438557943548115980827717680427360863997357656495056803775392212808026465253210466020596724642471539713897208425997677808687520607557777851106864177242498665354953085461290572679851602115710916724903304124511564977384758856492485097529300768538576654564095948548623135949988052465277616860982145609896252389277748250604903283848183780753019389369617435281684271324387916780767807284918672981938412000354703766334045520198309245576227325444324160497002972226216370151011489402774341711325918996853122399194778799953825947864840765439240285369853534179939042888871195947563222207137568447649888229432846417191123332812458750180337948747952186319506096496022988981815296296050370812523338916945482505241730771528008764458532080166186310688798289587800078034526859160782669152570552634228330843493120068932599583075215729207138816644320108929075698359139154850429435715004842173450109)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1393924196049983499771055942331691202131168]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 225 s18 13312 (Replay.Compact.unpack 225 13312 12487072643360708417847225974466411388535683184986260740864420271477476069965999296355163078713350870736718011348225257272632627857783962017347282186088948846255494457288404305669292125978749970815384250629550846005285380981093586557258608182041815547653548040225175580050832023734868716167489029696534837995705968476742972342518396710240165835483068098106862307008126052658020915742481107405366889702143818041998083590814433061691842034560973528410077941794698639431226635548956122083204492962438238393933882047776503474792130815307154859839967881089576116693509689641134656341139927047568639770251704952447924531248349111029417830625517457775557081254824224418053506740457135182634450695480596362256345294721270884022641842353567890042633955368085883057171513134718734528404130879893830872399332175032876659600778898304438813453226690953832232374152681006785291064553968163392859768717358553224048593294203286145098283379597806540639025502454785145093695824695028602236061179739075655736899805176050244421826890478534041371454379309843105703531645061295926959987791311540177952066384547251957293261716713775188248981717199092888113691187376424946993729499793270835504337510897423164815070278424350892150322206114299500748889329207438258787804157151663199903026156136604192140148536943681287518597084053244521)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957620146384940528828416 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13536
  rw [show get s19 13536 = 115792089237316195430448824996185360901915427555878881957620146384940528828416 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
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
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957620146384940528828416 : Nat).testBit i → i=28 ∨ i=41 ∨ i=44 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957620146384940528828416 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957620146384940528828416 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957620146384940528828416 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=44 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
