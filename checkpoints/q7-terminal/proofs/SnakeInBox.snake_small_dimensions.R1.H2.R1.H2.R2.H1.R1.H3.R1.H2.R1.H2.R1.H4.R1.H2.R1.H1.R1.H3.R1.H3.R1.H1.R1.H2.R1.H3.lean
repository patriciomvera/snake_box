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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 44531361898505)) (.fork (leaf 18143082815497) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 114908697059469) (leaf 114908697043081))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 1204243)) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46731190509573)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892))) (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863)))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 101715094462613)))) (.fork (.fork (.fork (leaf 101715631349911) (leaf 119307280507017)) (.fork (leaf 119309428007063) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562)))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 51131384602653)) (.fork (leaf 33537050976269) (leaf 51131384569877))) (.fork (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52231030448159) (leaf 52231030431767))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 122606352326811)) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 21442960056323) (leaf 28040029822979))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528088969251) (leaf 55528894275619)))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (.fork (leaf 95119098552483) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))))) (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526037914533249156) (leaf 1368103))) (.fork (.fork (leaf 25841275035683) (leaf 56628003282983)) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127004935774371) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 128104447402149))))) (.fork (.fork (.fork (.fork (leaf 101716705222823) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 90067113590792198824411146)) (.fork (leaf 90068884532267570048622602) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129204227498147))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 97318390292645) (leaf 130303739125925)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 97318524510375)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189333009)) (.fork (leaf 62125695688745) (leaf 62125695688721))) (.fork (.fork (leaf 91882494649641645491191824) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))) (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 105015777091751)) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976)))) (.fork (.fork (.fork (leaf 1531963) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 68723570860085))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810909) (leaf 1564735)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 1613893) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 48933703852103) (leaf 44535120453641))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 59928820162635)))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 8043744303020015894674) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65426915254343))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 135804653068487))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (leaf 103972048106303450790821912)))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))))) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025113761) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 59930430971973)) (.fork (leaf 59930162274341) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 130307497681093) (leaf 125909316706469))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 108203214782563847118798886)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))))) (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 61030211084363)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 62129722662989))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 110016382146554406048989228) (leaf 110016824868412175078228012))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 130307900350637)))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324327))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946225)) (.fork (leaf 62129856913489) (leaf 70926084202545))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192074417))) (.fork (.fork (leaf 132507057660081) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 70926620893241)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889492573) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3326221))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3408153)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3522845) (leaf 3522847)) (.fork (leaf 3359011) (leaf 3227943))) (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3457327) (leaf 3326257))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3309887) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (leaf 3342661))))) (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3211601))) (.fork (.fork (leaf 3244369) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539285) (leaf 3424599)) (.fork (leaf 3490135) (leaf 3178841))) (.fork (.fork (leaf 3211609) (leaf 3277145)) (.fork (leaf 3359067) (leaf 3277151)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3457383) (leaf 3457387))) (.fork (.fork (leaf 3178861) (leaf 3195245)) (.fork (leaf 3309933) (leaf 3211631)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 10201653272) (leaf 11678048302)) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (.fork (leaf 15033171975) (leaf 15301927012)) (.fork (leaf 16644104312) (leaf 17046757502))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 15301959780))) (.fork (.fork (leaf 16644137080) (leaf 105562780467216)) (.fork (leaf 94568200896536) (leaf 105563317338136)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 105563719991326)) (.fork (leaf 105564659515436) (leaf 105564793733166))) (.fork (.fork (leaf 105565196386356) (leaf 125356405981236)) (.fork (leaf 12885549120) (leaf 13893107776))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131956697071716) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 136355548954736)) (.fork (leaf 139654083887216) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [15, 29, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 29] (by decide)),(m.upC 13 0 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 30, 46] (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 24, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 23 5 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 30 4 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 1 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,151735020720139,151736094461964,151742536912909,310099059052558,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,59379802542104,332092513292313,340888606314522,464033908625435,340889143185436,393666775060509,464035519238174,85771840229407,112160119296032,367281180872737,376077273894946,376077810765859,393669996810276,499223113076773,499224186818598,27651248167,57720213545,62015180842,62015639595,57718050860,62013018157,178140481753135,195732667797552,160547220000817,195734815412274,178140479787059,230921334984756,230917037920309,459649822396470,477242008440887,442056560644153,477244156055610,459649820430395,512430675628092,477242006474813,512426378563646,398961164933269543421546560,58794086465,63089053762,55033827395,63089512516,63086891077,34536232497912903700551,178141555494984,239715280654409,178141553659978,204529834561611,239714206650444,169343313154125,239718501879886,459650896138319,486040249208912,521224621297745,459650894303314,486039175204947,521223547293780,450852653797461,521227842523222,486039173369943,21745864793,25503961179,29798928477,32174977212080062009438,208931102888031,261707661021280,477245765029985,490439906529378,543218612277347,490439904563300,208932176760933,490441517404262,486042931925095,490440978436200,481642737930345,34536448719079703908458,525629111111787,543221297156204,512434432610413,525628574109806,508035312357487,543222907768944,525628572143729,543220758188146,244120844341363,525630184984692,552018464051317,521231599505526,525629647851639,525629646016632,516831405510777,31947657338,33021399163,31410196604,31409672317,33021464703,31947067520,31946543233,31945494658,33020809347,33020285060,33019236485,26577834118,26576785543,22281818248,66311590025,67385331850,65774129291,65773605004,65772556429,67385397390,66311000207,66310475920,66309427345,67384742034,67384217747,67383169172,60941766805,56645750934,302267762492004626020765847,274910391472280,266113224183961,266113223659674,266113222611099,274909317206172,274909316681885,274909315633310,257312835670175,257312834621600,257308539654305,556419732115618,547622564827299,547622564303012,547622563254437,556418657849510,556418657325223,556418656276648,538822176313513,538822175264938,538817880297643,279308438048940,266113761120429,266113760596142,279307900653743,279307900129456,560817778692273,547623101763762,547623101239475,547623100190900,560817241297077,560817240772790,560817239724215,543220758712504,543216463745209,279309511921850,274910928015547,274910927491260,279308974526654,279308974002367,560818852565184,556420268658881,556420268134594,556420267086019,560818315169988,560818314645701,560818313597126,552017925607623,552013630640328,30507002302834934255472677865918667,3723878398533908715133967536333,35421856170492501987535,295012731564574974149791953,2525699939344351588941450088659,309522645737434884140306644,295005647204103767823323351,3367337155829698736959615799512,30506011840789485172599468301488345,311907879299243541086212315,23909610725211147210972,10469216477,36780085471,38390698209,40538181859,44833149157,3490025703,7248122089,11543089387,37853958381,38390829295,41612054769,45907022067,116561923903733,116561923379446,402469848453367,411265941475576,398071264547065,398071264022778,411266478346491,402469311058172,402469310533885,411265404080382,411265403556095,391704363136410020340699392,391706724319651455163306241,31289353326164871090434,33650536567599693697283,394124871286943072905269508,33945864629959086248197,191337842970886,200133935993095,186939257491720,472847183614217,481643276636426,468448598135051,226526510551308,235322603573517,222127925072142,508035851194639,516831944216848,503637265715473,508035312226578,516831405248787,2525699939344351588937154498836,101210296598,37635807919851809476888,257527913381994995692802330,2079965361398734984301899256092,111947714845,110876397854,3733767402735228284338795843871,295012141304800008190693664,461828554846755158853521698,473913975381508598435877155,494455678061052546466844965,2297839181240535331792960917798,295012731600610359648588072,2060145022143449308805405741353,113021456682,116241895723,301056917940763964056211758,24989077512599129068293972283920687,2416735832577565334771339530546,291385511383846930658562356,20771653705709708026163038458679607,295010370147117758516138297,85080409585223917500413821525277937978,278084965896596592349352252,291386101679666085457367358,102823137600,30830500685095895032031022117589316,102286266693,113023684934,2436495720376259463441191375175,297423793991242605182685512,2436538037502888989452999004489,308311653576219430940381515,28042366043830084112717,229723062631056051436032334,478750269027835068952154447,102285480273,112486027602,3773396000105323967912179667284,301050571450086497807700310,308304126367774272855937367,2198811231504886504404969623896,113022505305,102285087066,27747218134252147839324,2535609513438380717716632736093,37783417958417406103903,309521760131528172886528352,3783299521305122794240196153697,170161387127468202615645079795671437671,470287788290532664729211241,105505984874,470277161668759962972721515,67797605706495997883648211980384342383,309522645683378482124132720,309522645683402684265075057,24015571433298488652639064568369522,2535602258555153365631918969203,309521760077484981921517941,170161387157184808187556202357419348347,102823268732,461828407236833154376339838,3763492480381354750471275680129,309522645521242297663721862,10304702164991478401066422056653191,111948763528,28883300220580992939598538756723082,301056475002715806500065676,309522645683343297752043917,309522645665370692764242320,10304702166201142054406405964435860,20771653702081897369456455469699484,301058541308290038167736733,37783526058004213338528,102286004642,37192671763905632932260,111950074277,4129922732009881355041239863718,102284038567,309522645737421677652578730,3525797111177821447951515521451,37634727005355653271980,301050276302176920407773613,114095002030,2228539926482603772240298643887,3763492480676610742045981413808,284125610047548079492993458,295012731672674566863458739,3723878399419406515654096589236,308303240906033340366393782,10385831768338971542009828030419384,1881880445346907620353327534521,101211345339,2079960525695456527984223687100,2109671086638305654581802668477,302259054529800367040696768,2535609513438380752900200042946,297430878405763610013012419,3050428136091370625695795515844,2535592586705838537843216519621,309522645665335495506235849,2535609513438380695726400180682,2535609513438380695724521132491,2436495720376259463441191571916,2466273982050450724810612576717,36749283289814641971664,302259202175839138057359826,309522645611292299977789908,308303240906033336071000533,37634654943360616010199,114094805464,101209903577,2535609513438380711117683921370,309522645683349892941976027,309521760131528172617109981,3763492480381408740881655828958,302266581756288516842918367,309522645611314291016176096,691534197451538212190534726467527252087268,3525793483219698919142050632165,555407955806749507813094831208873450476007,101212262888,85080896432399607344424866670119424490,3793203039553154298817187156459,2357267558304590876233798455788,308312391481982579375968749,301058836456188620449812975,24989077542822864908519858592584176,70456386216624323759461067773664432628,309521760131547963826409973,111946928630,372358007887384040822149624,115170382329,461828554846790351815905787,3367340786149004507199608328700,3050356800613450062417428124157,3783298311641415349487571767806,30992789678531565876414272769593855]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6211291654360635143249215423901618507365513010431701939619794554790221971193169727195857006083657020469974223039466355708573042034055323436633759685138974174079943922638299605367852919710499100170646541811631385102233713921803349533867114785060528601579091034561448906468940314822337201623687324484000697218893950342205722698367388265554306166074538341652179038288608993915349356879076087920795698330128435440229672527603951298361959651995193239332502280796981361332987034388039167689657893432319378868058719605293422772627077146783558018605185588153856353195949571163669548149019563292654609555516308511425939791708561925391562578645343732877337310723301943860041985718674166645576403502731825112953064405075834905146010471201848486487376057246552363983010545543865995997328668972606251694815719286509578828268084272349596420153114707358142079818461012597721582915160425112022965579862499873555001450276731800559516746312132904828694815435267860648676300315474600685999247214811823561349940577251265332344533960374595194956599475478494839912176547693661588445979879490155687172179083441611697445930925926848391322539317325523719064647963376000458421818225689777511004642770189050624571570286558962143221811220137621229856446470643202154888050345036556027209796905085021788933910558581625261111552008015748522383735169619613796629951471065638084564748509290217126496830877176117137797140737953414594359976413096250518634808541319709076132523989779159026395995660083514628056871011751477030879383930886848206364703090109751887172994582745762418226874175208755213591549763545385930901099891246574257613612199205290851061812125102964918789069543778910671895194764426851640737781719497514233188896822785208828509018057400836662145678013226732686767116530809781224134045461955210197819640686698201585990977323954050656976026085790267954162542747543566385230458807737881518504235096081357081042240286784335484413406532463821260786139860422313879896222908146795586638813171834455063894615808981390446578311978398395453062489877794464957893169052897666492510854341683513752939044160678526505359163247043200372439947804570663941324697526191717187946873141129985215140003310746576336496408581449906316892951459644086673752879956049384792113156266723272022734256104440016647549297487624162697150644406837494978958870884237664302618046837491301918689544717554021092875042666775789669872750976200499161528022456600188241063930748186462770350909532285329713269531306836599961139008701661431280692816527948762986190735396789418186964487866705461418264869482845314270886463513641028094743378730019873012765999531267601025332353922201777067850098574823229425427984394125849755210051261139268426597146770028531559234722321306047419052517686326826964641389151419644916404963537780810833149211757791923992132545852405229438982962603944335257292419622825672621484578479904817040376461157705543456735536230273759773212082554941820836459319907747771342289852157494055737330320988031402209462688084846877111538716833291624814823017965345373454779265635503141165303156879935186036737823328448274810786002313934845203043394007378122507031240570869908148932991719029632254031233007724168566944941605254974473295873544072692736361348424626964693865948362867259376067854698506215195332671296883480228920726141224898813301162128844856412623312209112087934189421620015421046816579134563762195280567457242436668408037156834119167288296676563266953621498730480772390180917029822659275960115969513107627553687278322858549077850598555594695019032891425635761900687488729335035854303229793578319744229543243126043825213111521584553782061877041875023986130040565068404743737722233204721651738901563340500176637770569059264591337944502807668193756359038560451114537578206601642535781321747838415712469250556704223424429174052367832388203485321151406788097742063213720413493750457787612508336665262425293530528258508797449234114930369685575002566294386654720437904651572665634518067302938392323819467981366683560993159064958971608300243031652378483918605806403256798874781065560362643075559003769557202076555568213746208618446117866044799208524084082738635374073358423506957971160925977415062917403962820581934564314952171604399418110549535810801010145655107681133642138412242171578264611556101795200823648188915595716657040031648683033229685117543730532585241265896800187931840463142564843499933777561801197800893770514712104009730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30992789678531565930457468298039808,1938453072505124126963317885601132298506756,479948568225676996370371078,297423793991242607867564552,479958604479581744309408266,70457359891139638563532955323616924173,115168023054,116242682383,3773381483992360453135567294992,1938453072505124126963317885607733932200465,10304662541229516724192954207572506,302259497341767518455140892,22716853402797709424417319644860959,3783299521304960605267365433890,2416735828444972180940004954659,114097164836,4209150892753042071183292895781,31073919316944844212372974356173351,29856974740725743986936139279012393,115168154155,2535607095586705468456820970035,303466651661380148934578741,27585315141253940271372237661835831,101209379384,3733781919733707576651456385593,3723878398533908723922275439164,3723878398533908688737902826047,3733780710070000138483015848512,3763491271455589137245717566018,459410555597551108461859396,22717170333583424735482398665904709,3763492480676610742045980365382,102283252295,2436495720376259463445486867016,115169989193,3773381488715303467134850044491,3367345621852282965716307153488,2436488466673677724694029636179,301050276356220114594730583,3763492480381408725488492253785,1393946131070648503378417201441924876603994,162184964378319173067663356096038965851,113021063772,3763492480381408776077034000989,36749337333016075899488,257527470516024240295744097,33650104151658132509283,2476177510334501825987165655652,114094019173,295005647186089369313841766,302259497341767517918794343,2476107384224474260752938898024,305885979634683029876970090,109799772779,2268127411667032521142139196012,461828554846790343225610861,249922448552422044946299815446302036593,309522350535497504375313010,305886274800611405442912883,3723878399419406482655862362740,372366714822651027402134133,13203369744852706074891194406604502892131127928,116241764985,30506011840787714231125196656087674,36749283289818937463421,2535607095586795566837647446654,309522350535497500080345727,305895129976429694563029633,163514598081719703039442622885966910084,34831632655246777520774,111949288071,2466271563903663596975080739464,276877368242553078756577932,2416744296976998197031158059661,3733767407458171298338078069394,285340734711801392624997011,285340734711801393967174292,691534197289090745499707799550777822417565,658865096222756303902391921652823510094496,84416120145519756447639098199015985826,3723878399124258614864468775589,32470161148251430589095,2228553225847625515833628431017,454574999821002989960434347,3783299521304906568672933286572,696981374102783361978372380764608531010222,116241961647,3763492480381354750475570647730,277154422952952319776017004200585204407,114096771768,2436495720376259463439580762809,19959772940113096557003625862894267,2436495720228595412469614744252,28337117550869238256318,302267467254038449236808384,295011108088938300936131265,33649779844097590301379,36601258895891119215301,20284846164662158320711406885868232,23909718829193849737930,23041728536384761322409794609124048,3793203041324257920268679123665,4540129834176254675,23909772878986988360404,32321614270791040504534,297431911243254763545629400,2436488466673677744489534001881,34240472037204135482075,3793203037191682791817545257694,3773395996563116707419159270111,32026394321216353145569,470287197922664710911759075,459410703171527897864082149,3723878398533872701722326569704,22717170333583424789525594193957609,10304702164986902995967419068748523,30506011840789780536690616122512108,33060384698677232177902,11330139853836081800205657275473748811833152244,2466254643221995685269370573557,28558900523671824005096054224491254,2515763782460643948986347033336,2515764992124333326563903804153,2515764992124405384157941732090,2515784337298990773607721865979,2515784337298990690040006316796,2515783127635229254868411618045,2377133843235266664079709704958,308312538371322039957983999,278084522940520851268702976,2218658173032152683010557219585,2387030109256474025168583267074,2466258271770738362762127217411,2515764992124405432545580159748,170161387157173928150219507070226404101,2218641246004390540363750707974,2278072040624667082946726859527,1393962083348219515827364241484561250259720,170161387127454901184551946952273564425,2387030107042468368978693591820,2466254643222374073399976661774,3763492480381408751883483222800,30108185147923100734225,32173968282603196322578,33945143970446965805843,34535439789602838221588,29517817271173190390549,31583672463447323906838,29517529023204852634391,29517817253581004346136,30107896891158669955865,309522645737445879256584986,31436639013189729227547,308303831273912288226480926,360275538129065881879253791,360268454363168795297649440,340930363831959589640278817,442483380261475680100225826,360275538129070280194495267,355439244482743809409618724,423138205676134613663028005,308303831273901293110203174,253902021312832249476518695,406215605402765844656952104,406213243949297436000260905,324003336069786156507730730,279289906697023172663087915,1257898213499540007081870234412,1257898213499503969488221246253,1267801729533547841065361478446,3763491271455481050856539722543,3723878398533908730530352501552,30911660032861337989466484223644465,35049271596843900279592537636475698,84415795567524424396280674722102874931,696981374102595161235098419262847787504436,454574852247050402700890934,493256788495342665231176503,493257378863210619048629048,4090272371908672979719595070266,4090301392622498481251604566844,4209138803052015969734732485438,4209143638755366494641562391360,4248752881947676631531862561602,113023030083,4169524719433412293938318611269,105507099462,475112864947218479671546696,475123491568991181428036426,106578547531,106579530572,484794307758040261008233294,484794898125908214825685840,489619974782594029768020818,489630601404366731524510548,109799379797,109798921046,109799904087,109800100696,282920816586847326348251993,282920816586847324200768346,282920816586847320442671963,282920816586847328495735644,282920816586847322590155613,282920816586847323127026526,282920816586847330643219295,2456355958758781312716815471456,34536232493511633539937,2317687329479453290847770776418,30255578934535570723683,34682797512225863111524,28337333750042583896935,28337045488880106607466,36602663928806581244779,32470161148247404024685,20284796639806441709977091107197809,454574852247070182097589107,1257898213499720155471990952821,2505892906980683557664488035191,295012731618629172310709113,19797969280834683930549271726265210,18661797771563159662425473600721787,291385954105665107338072957,295012731618624756815860606,2416750342639167902335458448255,285340734711818994744169344,3819512132756706178,2416735833167861145145346495363,2525695107773648276458404778888,3733781919733761615448401384329,2476144861072528324441068770187,162184964378319168934655794120283394959,2387034944959824541287104648081,2317670402747001198388252251026,308312981777792936201655187,85080734133505068915752721102109676438,295011698492852656843920280,2416735833167915194939288753049,279812878904908069674180437794372588445,27156778182317086839711,156867889997223168684656616128699700129,2476164203885642158507327034274,2525624985795799388758018593701,308313128739189992433128359,308312391481982578569745320,295012141268764605508916137,2476167837747515523384649094058,2337458099824385558176601314219,264782796933714012697236397,308303831273901288814613422,2416739461273719729718365950895,11151717557364347468139342801340338598374806449,2466254644403037751711425893299,282914765478284221047968692,411048357058066173695497142,160190797717480926928280161294508757946,10081102089498557185378438078499934931316118460,2535592586705838537851002164157,10170294133399294109311005329875657360950989787,309522645611320888086336476,85080734133502651064185549435918652405,20771544704115466870209505277252601,67134046473138351511050577483606922235,277153449070441320806481346283101099006,91546620927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 62378858560833031054576287381639056708123325589255282411710825982401312341659209901235408762656313803706186862596047263230911486306168827465824096475515743306334597936835952838173464421405779135209231185079451882538943857995956557666083809257195674745340744584336013071775854708981846492709692943743360578949206981980234904848147891999617395738342957585003227550793864037423167505060475170692178632540361178705479292854229705994039011860110928223930061783560069813350085487052740819167297704586116735730080159095285951707620585810991291954260516886981125171266527896207471868138508458311528860673579374470662410765811554904345233115127283927094873428594220592963501734724051048693712429527847981137549051061838129276643027353337692448575245590366824644531535060984755579657555268053353934806668976822814810888973287405063039503633613803454174611422725148189031149366952759751230132787566070406554866176000276153888327181211204804468875023800191724677518643430267401798457818936471498498966085866847638347272561956134650939088788423650897123907582586149193281281738965904858286491222499810572984241015009029236612968488038644415618492200669417912257714484961954257922880215765457058159198604187148060097993700004447440795153555517843095220264651808942399254526194775390152467619255132677968458364752671119205127770890763528879738540505430905491754925248777084152080508768945715679289866170331099417085230878442692183419848738151733211155721627089300975481353599386794116658304848476965953149418484320265904542995167493240429668296005775321384942581864563901834132590027162927713980363164691134454375585003977005961477530612898896056832056741970384840782485577480808229521566249628748397746411975203152682719953321869822716244331597768790118389049434843638396721735434043527314406278056590930631625954982174717702898252368467730562211404509852247097841522549982973340557661852056543259860179646755110514831314166906909813777718005600123020836404184559935813235321891014561168577079710420273264415950793410999121657735450972905685794050417244290547916964804005619672159424997813863265952609819271014032307357971806293286314484104785049666437535368279348484378539068721488298605931697116798988503937759098448609605362869578955288976728661033820119816603454410935640289279233926488517345555153042946655815314166067769457668964473367766938316213485481347748559134809639394145310380230115569378505503865435385307878957341019967579333390689789442975084968773759331514529257110276433331848401257688831182526657092139661224729249155039010708779971932200606237814679657025511194441756393204916903842132728503725341834649274003122543852720557242847080143140088234426820036775956044995202265057608002661252288182281389610693507408343815344097818018489315647835020792026872929022703005602671140067678678903706144590006728222270929560731394576131688379933743620523464757826713280699895374163051254815959231905811560531339838248215835895113959889891740811935084840672538323793769075337150149918598758124577171339801453589328218911294179098817503310798485336370402408071192005901767344290569553472999959589997159104030869960571695665145492687236319100011561684681802719469249946503678439562623119702685603295518422628140041050380205436641779865667199561033199907943866887731590983018374539932262562527921900357061652241724289450153486715616390972467888462009711971185337903281868776764239653661784541617664137620652885496446125383952908955180614821185660238401033926180223588116491895347374372138792347496533382928655909103972056785614192158115397755453073411102454484924733003557724485985762998862349827099304451576099297894934401500154528296306067834684109531478452027771797170691142426047244167007581756210239511811756164471814550263403628912276821002505159386374028483596480817748024666030671862364377311629968503221040046865498823459467073825512989146010912167583448361142814945762458392981707453743464009685593673312509363199741335567090352)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5709649634589860699391478786239914146945471492,3367337156862788462685952021516,2047364697973484414159784232609026472023056,279811905220486822755186768686405522455,696978715322273223973710376501422668944412,30845766654107052020765,3763492480676610673863373526046,443691420259010822885676063,102285612064,1230588659522195703883435436974704009679939,421296978304365010280812670081342353855577223035585268548155380829,277153449228916991009379161167478527071,16770857370669050256152377948602193532389823586,10304702164988673919436088834692204,2416745504574418062178744145005,2416730997464582686614689027182,51427853734062928991481422146486087281466132426813226789803127,1248192556024252897750059400435963356154521565572306049,460609592719251970575701122,4159633292952730481638818845838,244588337076039802588686110220977738895,2436545287220307378776486646928,279289906678997778231399570,279289906678997778227238035,17363723556929453043558410042217620,28337567983399742739607,163513705180270131314024230653755331736,549962108708018707482251286044621739857049,2831207078435629273957365194288829333488541094037697088945022076579451357284734116,32173968282603196486821,61149356139072222536005628373580256424,34535493832798366831785,36306615475246240863403,82955769004,286549955535177423356171438,37783490024808610927792,10304672454428764718536550725424305,309522350535433726526887090,95841588403,3060328028448395935792596391092,37783526057994817868982,2047343430893508856518516177117276456228023,1328619228187190663352003563882924587619531,3050424501049698372588841571536,41966770107368231200014588402115310596981652214605412372314110486166836452,2268127411667122595333709862117,22717170333585195676965467746669798,4040787420632753455921579234602,309522645611320897482626348,3733781917667456045622029194541,696982703330828670540887690939094566999398,287759176754973586400646503,287759176754980183470413160,28272950381402865995230613330557352785173681149094503185184799021618599339,2069121502376488532258625379062502541661614,2307797108824925572868450817456,4107742508908418481,18662045389796671580519756151657906,2535609513438380746313332135347,2297837972314715717163786212788,2228552016921805903403476981174,85080896432399607344587011642351162808,2218658173031756291474678879673,17363723556929452935472018985326010,2238416850724183394544560215483,37045314008291889780157,28337495925805704811967,291386101481450518387627457,291386101679666081696847299,256320609110236663533704644,295012731672674566862411205,2228558065830944903022669632967,2436538037945628872629344212424,2337507670653596706381431477706,696981374102783328122250460749541778822627,28272802101705034948566784095300092052736144895923435016527464419248018924,11419370051901996838606348146958189141950469617,213516955495826479145361468415219900412925112617777334208498106263510694401533,5615653383495219040880273615662429270824379345733233317375]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15856401504173755378022443736970638333814565246342316862672508521966402496417196928251643509925944746010157993824163420664330934164209237983213110656820572391290072425233966147624426167792612131256607127311111714522785409299964370681017898262432473041675688216746515667939577894621094935813602757535626032168745626340611222080307770365952912386029578158653520990802738630311632357538652789739538846693473001991713724775528751220866009187287357415538494123501631599624437384074759271093523488373525182446274518326486321129418739190557654661353974585419014978019244605226647101353797138614641479758166098148081009969878521130868929669931162402709791461827886540926076963186252428640973108660879841223930786105228276767766735653731425439057956055148321389249883827426928830594202367257426490557624054042224421597511134197808591131868050510801301389824158018680056482525117750283277216806412674972258966534686798491111891467470537137109527652695614009868519733205693636749050461402515651985181024220734469181323117931875671470352601910717345293843244212723760797396077268586806512148386570622216521505471528860544419875449803770835359666630425475818791139328809568747244654902396817797475155716582783131064298862251146768468809807452811021290862377263520963809025521141961399215181879484003356597792945664327096595735101797883057362429743498282478138775402981331681829307671567965048978478077483948879049339876546356501511251861169162450081348125592089245874476774114640362998433197721312812135980582267882265466073059025888068134939014636435015260414086598803935410704498206299598339760835324575833618221701557862290568632895160491392748063840392411376419619966735490485963809266153993385680603234437028015538103571712042021857810269625725192324719602566541104391212230641269473533822376879611406688343559037688348221105602334946731155094317442539020878733504966909500275465727461742301091887980662762034707830017966864461324282904520536319363388337159391663750237597139524424376852040340119953346634571466837339137443468717006211638359307421191207001279976106814656514920208478189056421163168156620988315674628591051516312109684909011568629318873427665545341201641273636058487147225344853540849129936163014535953800122281259300922825028411456399779227474344258407586282781754485251570813141942268225220793040737169477145288401517219277973349266506322287577049741652371440703641936209064671579252934156390089460759541387626426716436065137435335210845094183635339477489870921735920487610916338011769855237276848893199525941168921196520748932930592980729863844551824461655877143961446034468133923622432229853299526302833124955113816271356203826416005645423625376259607440441521549046234145417542368272275113178639375145722954336578337977746383831829147498218040621186117189371979786979886595732443823575942293940034784450202211356143081058973553293640182749690405136010003815555835954694157319103104819246221211704310694900669853213762055904178010479456830892648649206453804238529210514469785230262335397758549554736563069817425693858719839065184191923913246425736684386617010644265087551664260036895543303864382)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696981374102783328121069797064632454518403,2228552016921805888008971622021,1328615238961551985241418645183443440244358,309522645467177110828193428,1388516896887678726222996641882120607733400,299849025210844260129281689,20365995605281247586097345128961693,1312271051200812583571164243902809201710750,1350403942564537833399225782042702287705759,276876482852898336196400800,2931643918988356115240302417569,164178806342241250217923298087833441955,144902403888464179111295630985744357034,15578742729772703643040896451090093,36455018197933184128692,2476106174708214709577570916021,696978714185903634628921937929201616295606,298634195694498312483772097,2436495720228595419067758450370,736400263281065555128501386069791999726201117893203660,35126023839124121130704,297428959638095568348845781,309522645611320887280113366,29518339723916216669911,302259202175839141010314970,32322082735325394736864,295010370201167567220512481,10527198655919913101539439535556332710306781052,28042438110221288937386,1361287663909043520254777381361671472125868,227305653569584767202826161,1361289658887129440048280389664088835233717,2535609511666448367960056043446,696981373615926269470915442552304879703994,1285060426603059688532029074533869735122875,421299791058940679129399593214162114904270805261531364748021372860,85080734133492979066594167933251491781,19230042004891513066336222298773446,285340734711810198651148231,259947093583189105867265993,2297859734160186512993977931722,2436561009897618968197820127180,276876482852898333780481997,3836152894397205858900489783390719197829011406,309518217906306064357267408,30992789678531565876414268742539217,309522645467199112336873427,10348711026563363692348696702363771761456060374,34481304692310739782954165007095768,30506001937269466199600823354562521,301058541308287839143499739,1393962083753946968701547716488887103657951,34093618750726335109089,3892234614885201898028365322211,170161387157184804940532860442506172390,4143813095423580135,461828407020607583086942184,2535607095439077382511394199529,4050661917871631396599383660523,3050424501049698372587767830508,24989077562165678022353925388408813,308303831273907890179971054,309521760167550372834744304,3423140386208716786,10142403264407387126731452154419187,309521759915285021760067573,305892768649057679571949559,305892768721132865795921913,3763488853161210035830299432955,257529537037775644066322429,658853796405439722640914239461843968137215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 778234508729416214823499048187071417511777126218126654904938060660377428625529419746620431224411225882221469320154036306006108732353071841930387438277681931289756213013165044871123844470273331468640702137305618785034775158062074246800254089795452036324302334054661703407301915482140176990396208859307926255944291203683538753866411447951039251662607348421357885270825319473753747499852129062856464218756512048926130700071237251272494692520372919572717646580774115431658756253175795383286795366385215810575786005174573267289743520568415834782623232625553873112953345302817489027361938484615208701099398589681460145565685044569216468104974112355062516226429600915723265290110779934811544108294155122995296125283552434931338941250843552283899458277119366514090463513093810729944822235992982478485219188529078218335347480057057141430662865966839064326568415080319989035784832939670237570468751347214621114881640439932432085453661897455959791476690772524393930211865510028645402406469575069950604972908356526340121304030728263917748664680938231120374105513757716286175424857610623052002043747961502218395525774008227315907738216950968105793319230584130319719705865776151615439183677159746054691110241771631850158111637268462116713616490759088055833613531564720797696058889288981569276485967978624718627838114497656135608644221997383067082819953099709356622507927221315604793940762428738810163341894035715185228248377713286806688186120066430610549999509915981767607308703589561481524003967703841872244072485556697181048634617961730964202188937147720972179806756584777099094742915218774005456627631465420779491493647324534802622020649889944021581436409253744885733695372688655596887404641837678943122110922924653661375729473525026286162494962433410684064332244004024155405199680532674322591576218100613834372111625734757921797043658745270018471231367020427753497728095128989990886221946845995075319178252146105877440343689890797364631183351749808737875109468151081017932275520181435505929310990032009855213461766397763860031602500916706456745464947525323911508713933744334011690109890389255542301018788738349157957840170034146379391331795599832471743194846196324578309684145951631497530351066643099383488348007389275857910029432247720472965506239642716264807813459913654284767847479314835265526048764650566625402179362719763409055184413261054448752718643511669812700941091145669387950746480503227778298462865486321691063365329119896503657304198453044808966707438059918044599560172644639101231897235253313233519011235664366547749482241146740113639310708313441275524080381446484719453986765512922376905747481799779202967391880666868593065516340408040067030341960406394208671207372130614078149314383064178677401118188899780151934805589777163840551624281740126813213594632252092093370161128755080258380109130018399962807789206710391201482456712847748267687808946032937647872920689089190932264012992489526883851691409141249321849844933100185205295792156964595903627310257087894995768494590888943298223355109550075114234860881229195567082298526089699788490061573144471378769682332072204339632911560633387095834041641356470429914966011145226088)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2278081712621519810338830161925,2466267943767591090154230519815,15416493386690639870343116580034571,309521759573011450078992396,455773889440793453876877325,261155133526676654541412367,31288920883831541241873,20365421138231644363140675460995091,152212184260115939220660529531593955349,74445774203715787254945616538280204310,493260478438632557954406424,32617663014660034664474,35273309543754053523483,274454203490631046900324381,309522350535433719815772190,295012141268764580006500383,3525804365175551058874964514850,309522645683396074307295267,36602664199287515420710,232136189759849295519193127,232139437269527187453941800,295009779797257610433042474,24989127097901136677734560738089003,301058836456188616423282732,1328622551581698688971666663038947820574765,295010812923025336249751598,2337458099824385562577063778351,3773352469772257303688146196528,37634781048553328580657,3050435381382074904257051629618,2515764992124333326563098499123,170161711735163212030488837863302502454,1901671769201714720458137409592,10304682343441378528099473394309181,309522350373323924439930944,44214974365898902536844484252674918008472383723586,2387032521352044518912463149123,2416735833167915194939288623172,2535609513438380717724418381893,309521760131583148199024716,309520579395827449620633677,3050387024349290319090063022158,2535609512847994848568916416591,20771713134087214659384079620970579,3050387024349290319090063153237,37635789863667294771289,3367345621852282959114673985626,36306507388855183972444,1393962083753946968701547770598058430044255,309521760131563365848553568,2436557382677474330519436204129,479958309151519384916858978,297423794045288006176938083,391706724553847431879596134,10225109599637741990550980380364518357369782053277582628980,238184952586128548187150453,2228552017806835285576793921655,3377203194720630711663431948408,2228552017807249618943145875577,2476144861367676229619079420026,272040631477986096472168574,307102579966384845933779073,2436525943521749829172438276226,2535607095586705481650960504963,309522350373304133230172292,91545704581,302267762492004611255801990,35049241881443712377145271124760711,2337458099824475636768634411144,2228552016921805903403476588682,256318840042486368486103179,30830500685096632955841576960923788,168166165811068937106014893298071640211,1252388663997044768903163283301146961123477,295005647204103770776639638,295010370201167567222085783,17688162846152130068757161623689369,284125314881608709078587546,24014927624686742370886763183380636,3723878398533872664338930374814,658863766021046400477284489219673850255520,67797524626382444011397843746247809186,3367337155682124784364033808548,232140323415804269529700517,2505882025615091126907235735719,24015373314535170207209913720805545,297422908529501671079778474,2436545286334863663240038783147,149555675508627120747522684244203804846,205376111180557190199366586613709805751,2525695103493445145635467237560,33832327020619486815331351280916667,1355847134777367443422545915224913008924860,1260165177169609706096111527340017896493736958324054206,2060175245436675758910058469569,11374741344232818468497021371759804547459979460,243021246520722781740603590,308312391481989175639513287,4090301392622498481252409874632,30506011840789780536712614140745929,493256493401476282554915018,3783299521305122776650427078860,411053226980487224038824143,249922448552426884191353136115234937044,34156845574283226654767691946825947,276871759855834540557342940,3723878398533872664346716018910,1017715208382050300251315152331098527013199878228744419,37192869922289237235941,205375867702510262222590531748359706858,85080734133465167279417053318921099505,460614315662265969858451698,3050424500459348492647939053812,33797822254624552360182,276871759909884328860096759,22717170333583424771511195684870393,307095494705136548119058682,27585225980556892053241351174396155,3882326258719940343936451811581,305893211316826068484102399,168167626293139807307389284594804070656,32616690140372225661186,5709682301696517132684382637595283649372756232,30698553024673011177738,308303831273912289031690508,232141061844209301687638285,290177470341320526220237211,1393966067056379186639483161014257047312824,1393966067056379186639482890798279405083078,11419370058544566707390306268789248598383925744,93547479546819679820616466036452017696454210886142,20690424964385471193222758127606271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1091347551584897080957745047285502250781620050779075930004876786343614797708131048684540819795413120874629285549231097802162503464668328229048762501875551269780541063133009377786397479116554492564709684753202748009630699794074165418618379822969710925424503021503593893905746265599306334876444600296145605227174199599026419854546082904035229426231850708770969144885496443146675992614815348122950911491283257733450223227334559245985769536150137495592091029042557708453083630504814901388451202440016546094041899198194617322849115891168440882634451152702898807986585707164163174968010867854801026740399563754053822907385003196111641065420615777242863796842992971017291511725317610616928652607339052423159479561019990891412483589987511469166937374751407300156312363071889087935547580247882170697255393882796909930239875770063341781864063525853378267787835597284503506012836448615532622758787486968265204642916574412080017149367866127119390958502034076163722359224077941522797505617816898099341360625206504620999875341596680277983369898210928454375087697383536901308537073399436194317681231105339513501341269064281718550668072312537024162065028969803056480378470223261234863321871431652307524695700021523036372396123277491957049749349323655650307479650222835445713731410133317100571333533164434450111474874261905479134211168228539583186873230281092562846903512263168298592038405559515490146444711714042126778972346970422931449342223586022025088702067471152371970375275308339916661141729687009048192915858756738190604813106500910534115644793845383079981964979569576044392586199808778890301935120470476290579635906588636669576189325558876934871635228195326769215252643585125004116034572140727135199768118780643648761654447128723747668367355721521433090961732455472529869067332228154524100505613295457611610832078920059190787195734925932225503354325532642239151212494766683258126810880505241199600596828528791000708701957598365913274997762533949639733205122293205042161217833825253446948442153388961953437548281986653138084852121409240747492583825139843727628195058831505664139567740937962985797204687108973400833572647816558075356052321848887374413199969076478080778030923946606780497539990779397359503443378247835325324134571220585021726684996897312102081859803574372534064249331673905467550356665001785547661328964509677314127256724998361967860404275692132760413287529952354072313472741770737694004458354841138886204659299701306546141185718802340354310803267728072987184920390860453550195258946397217201129573848787910900808595633631303693623322111900133425871709116567055755001599846662502327183228905292898476355360614520147555756811765813530537874555982187153335138223373203731446645406547191763460613557103883022735368952899976246897160071519581706855659642482208444475422318749513154541109932669473357240372788441370188433604099568216296293982757910695557183878776556627797182711500381715545465640852246097785104702880933338057364671472041033436695608475996047012252318917398713033247391942565887093178273881888570642141523618170371844096983341728017998605418671788006260029183953788540074284045392907058144822663145653172602957512067459435156738263383225722278232151757587473319170750374306768448329560945153181081043659105723916685968496380156502474190545228470516950403320039383117220907520211572498333180605862390151911179173)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [33945143977044304173609,170161873984468820345710939664747960896,37634745028553745439304,3060255481682175350000681491017,4017553956854799008,1393966067056379186639482836755070722644650,307104350277216629134727852,307104351286161486278302381,3549205980934085295,4594082886394813104,281713661888850952840026802,37783417916627104864947,37783417958408547637940,35126834603619243170485,31436639006588096060088,309522349994931395518700217,2387032527107716926675613653692,1901671767873459075158502283965,37634745028553745963710,2466253430016441439530350189249,19960278086147424687383575307229890,305895129976440694243203779,308303831273890294772243140,276876482798848542256011973,264782501767774642820324038,272039746358481350119561927,20041358196074371364461795717683912,309522645611327484350405323,309522645521233511772429004,308312390563164690628418253,259946208121428378947197648,279289021235282238562310865,264782796915679820830972626,454574999820965605759785683,411053227052551430178740950,2436495720228649453464509323991,4209143639198070324804252408536,1257893376615922043660958735069,1881896165367509749794790808286,3723877189607999037300553325279,170161387157184804940586969613832559328,2535609513437822187798076267233,3050430545678742395942117087970,3367348035571725408464978877155,4129922732009214690340228733668,3783298311641415384663353432805,3723878398533908750318340184807,3763488853161210071018967538408,10304702164988674459868046803376873,29856964834787577992600490628913898,33831970449157917228006705197619947,10304702164991478743359784409111276,51428197150749594620288036279727416088417100304023191861238509,1263270388984785606976159265425265105312494,9087618921352024811390322480585455,1388518230010332960713868485348841427573488,10385792185695836269885367168310002,25070296340730316931745904729922291,10385831803401509677656611004127988,19960169089388443691848181800868597,84415795567515960144007297550290393846,85080896402689045958097187395152943863,85080734143368688774363780433075673848,166172810535768285987940306368754326265,169496691514600756586147933799960255226,85080734004719403193737504735049456379,80427705813114802182217774076443368188,77102688553871819059429653044181703425,696978714186309728532488657483610155031298,84046380658017714139337868666884159385055281552131,124232813523199499542396869181042300533244967459589,1248182324174529051580930222212465619796093981994130182,1017785366616355736772187849979763398216596598760807177,345606332816849276606123645024499533063876019170002893286323265098115165920010,279812960034517467256709745548062235408,305886274800611405442390803,696981374102595161235098419262841076456217,84416119897857997621231704809455360795,11107099728096437515142092565397331026569599775,10884048715314325628384766451984207245547150115,305886274800611404637608740,152367255374054307590207914121640978149123480034085,2228535090779325331316591237927,2337514925536680037839022496554,276876482852902735050087212,309522350283243140362935085,2535607095586705494857716996910,308312981777799533271423924,2060180080992452322434877004726,1743228743095197694121862142905,84415795537755828520043395090938600379,2268180609716298340578940165052,766329988464554142361446003122612898501583728775273405,2228535090779487476296339364798,93547211872572327642868128201227125694045003717570,272038565226472660842093507,430393531643407235837729733,19797890041790804217986280237177800,2476177510334213606610425715658,290170534041230236980911053,2436488466673623688094765652942,232136190786685404796591055,1822460533715320677875035839440,156867889997223168684656622728185387986,1851340786573205404646491160354512563903444,10884075942557275600637191778385415789967580119,307102431815925334666124250,2535607095586795531661597350875,281711742977052348728220636,2525695107773648283055474547677,308311653576219420471172063,309522645611314299606604768,1238086333625308026694462643179,3783299521305050719057461844973,2535609513438380704520614157294,1393966072005802158931327594694211350305779,285340734711847580704873460,299849025319003227543575541,36602663981590121454583,309522645611292308568742904,15578683297769009288208008463948794,3733781917667456036819493723131,305885979580635433348996092,165508034357877941549763662685065452541,1165259762715644256209777789876685926046719]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 954158342263011033801184872977359780888811514335973727126575153239469653006204958956419114589802665206029117998155381894556490069922612304044930451318534727897741903383927377883160076103506034566123223153440151696881776219064061169818795748367559985070472447889574290396261133112776294553998368968982642982791991101651177489285083928466608843750160806056494577102856426717904191765538838936975042152782544062793692068292941540525870839514639665952807321962186186702108984823115683871862983343430378241304236494794795102762858537178973615322062754677672142869945804587956948460627272416254663291723045884453579767591435351818547142195232097767661707158148724290888576974932913351045839080495070717193122116775893728149409041948476994191716736837775863294597894699732427782955281810158936718680869294422068712956323384245467532767819020410166872740113447333562924608874250291492477420609525511503332977089248846399251444890543212320895710501028600286935088327845504326339395244400374749400334333293500916844589742161069670524080277692996475318821845506827405837140537053972956461974761876262753251005592537820007154263260025426229743483507293308699288473314676896366334977300712367731689071142838978800461049130878314180994069121776178094705733608359426850613054351820372482907919889802879635874009676575804847742943480380048683896475497644351262950292646337163181657242934784221511510240565956589137618394556489910184506386570587177951306089869660270898132402198590775172409513926636241870138057546457322411270172408214775895288475645373198484664209351811490862767663261660246352831245882154796769925491842721325926130262664685532945579083378605904606683224969325863723333888126705450873434362193416746495185151473655867201113893810005306355193607504146521503753542918539542437724858149153391059667703828822258049804028428700289577913377044940906235231141902172952386579756074414490247292134734607733936681446690401111605108827359627679285522695962655705997286279285694481694735908201742330727956952194789187303346323620259175868581496928066288021172745707016155834751490277800126643060548976782576095661104462041527810483477754196061717276627785472774755446125704067390762876632584568529413656062136288397864070750700312216319076106308225854793931853927286944313115737576284815559881874513076007929840619801083803195750250676925807304842006351288189548352927455540671723416836891554352003733279781998972219744132295338916759763197728610613272338857769073946000177694029506189087120638042818846278032949306072642083327756051839502845556167236426623342931965986360760662325642707651703550365330855581521874142913124892670955803646364379761428796714783115610228701346318085481888255113620821016331122101489522092535376728031194991028559522608759182920496190474174303989251174260165929484323643362916109609192346759006561126161171781421511522678882045240575073613089201195238973658284356604201106137916241269496289246782406303860483461915520840761178141872772471367326961952738150083663529141169488573406216880236583826616187049063530661676714817371766782217167061185982894783141703733703653252600839870997389247275191176753955996223942095453530627255440937160594966775793432403712466067498151153088928383171650515603597952045902207075478653294034541279567163171078496782095397072307614939696424216399198361777205099422035277335010943503781931363391358907070226712354777081)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [142243623378374542994087395796564581376,631635859755516942799583328910709858900993,37634727007558166060034,2386996251363792715008245799939,2505877187107439153046144162822,232137667138887787992849415,299841940706251253621758985,232139437827973541247884299,290175847027696876595223570,307095495515865831752834069,163512407106055497606972960848680131606,24502408684908899884795727566806039,1230603282409491843918266367004386586008600,308312981777786339131890713,291385954105731089848114204,309522645665377289028508701,170161387176995472346557823917351771168,309521760077484977357626401,2535592584787088904016773520418,170161387157173929478655296354956352548,2466199027616472814692344634405,85080896283817784868445319669868370983,2535609513438434796092506741801,20771713132869729046109493878725679,3050356800613450073411470662705,3050424501049698372592063323187,2436547711122496689609221282868,309522350085040771729628214,276871759909884336914471991,301050276284162521898818616,2416716485631804297076852038713,1388511583788808407550309123528258266078268,85080734143383198392956350007671036989,10304702135967960400221123665075263,279811905220486822755186775288039218241,85080733895780679736624040544194829378,2476107384224474260752938998851,296214573077765996479421509,6032620893468080056648893757542394759811081316034114755657,2535609512109170225729085283402,1388518230497150359338124037827282993126475,151133585647605209121987662,309522350535453511024811087,11106952696867503871949628686079135660491414609,2337458098938941842632099404882,309521760077504764539870292,309521760167611957567560790,3723878398533368230394339826775,3763488853161210035821708483672,10973186357906720921986753467431332256587717721,165507790830268679532511307703632534622,127621303969881861491098342743326334047,170161711735169261529599441450762771555,20771693327041715738535252530830438,2347411190672353560825658612841,305885979634683029877070954,470665128842147467173206928412495342335715633137304299936947346559,8563954436618376301135137823358614712854125729,1897366486870866119497253403742058702451926980838058926208007411111956373958466771,38569651993258405281529923138715150578662740151076170676510043,3451291182378142487374835309121510417430566650621657169253114993089930,28272990846016684946901369602611091344976772366479005607547655671010729404,421299991975236068810892479426891492783264464562331972801097801156,163513705180270131314024237252435713477,10973219025011673613057445697631738572217097670,1393966072005812017716664023347488868933071,421299991999854773052950333498164436218301857368548548665240624609,1344956105193903735217760998165697771085282,88066000842406278313203256935491996629456394526182,50825325655969507002269717886038383347447826869538826821311992,168166896027331061212016084302520393209,84415795567515960144007345929339182586,20771693310119853911418778222075387,75733233194799960205705183054262202565001700791085087423340031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 167838279373409461279339805021186895896648202857764690333283933277234570053894656422876180459142573671745338569497049525498898156975302645118979138644100688092015180024635708601999421969905847904645901063055559966373787665573946360138239695536028575185025736335205670864252012317986391289556295852798105972390860750494045251681839250765639372000638391737142164211177850717606268251205079309620733819859479332967552654642980065948648656190715672590577944023162677748191787382160488684776267405748655722481228286682398963791175039730513597535658113765842037117990270827473005813493912557668476547871329597784766915526391828370019877304779362836453344916950304480632321836454166568819547209164271936757384213980679212745451099384040973169089549168836586590203609411359881194225771860724009282110244624586555019236033107934848884143789701628438811768990727207474450376523389986851380836129508031277539707455821606622109344051844385044127243702906575303059310366224779320603713689178432229310548590415553937524158048881506592950682020394962148235005661387329404921758976752605407323662124842760027935497099977662574565403492069076249980567664857955010224621392814327368812282380570679123099644401966119342648763016079409767722267371485088529252642781220141819489649519217387453081844021100685004382721255764754358988643838088891643120215008582348834642171502769199514037896158192296093355662501976944394028270428897164326019867457633341942755241511339674413286329073131713659217185333785393284947053528996471057995647107188447647441323012782923339284008159814620431483919631939571322624578207072608151074454553630690531162304118743522969047212198734105616653940169375922243786612932032604894167418825894378439498558682944620548717105728306839886000941830570852303003882598891635005970416556722503211918508395386910969720614976884981365852282864024699017643422918714620045617683922139878230647417937079955398947249417368704052743374961725625004491349739009893856018668508097188590321389146176900590317088414876471437918958525418723670789848849120101091175940077426779903455950157905870403772574916194694742543499821380778052475907582150607437956773598743374154574953550285606200344172431309849159736430053898531991957173475172824673710589239571637330882658784968845066454322325216095220874643627630093469028524319076309974510280414106171892749490860840807245588318611648270446964198992082148926009202883591559214543758519306156091610896220995569082095331991698510116607181361915914399840293997087817443811240224074269666866912012566134372379879989551806622467504216627428307754378856296546186745890059395942205706562203071943469494269525613536723294264376047648891600528451860190586999040734311965312107084709691111826328325113021495537030752094528562149022152140557899091884401099239510596736101620538191175556453644551240706186833313626009122709854069737585271249823178086368981883523437851325316928511655327629263750816806551118253293427433928366530748342780975854594494124782785616506321801247418091420997368244886245957977072)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [166838235523039387763835508649670712894,302259202175839142352952896,2693850619857224027070871641666,1393962083753917244847881826523287425916483,309521759915375181712629317,15578683321949887404290549089312328,1377607923699847395715645959524531767877195,30586745259800272859973932164881997,3050406367162404153156858846798,301050571432061099081244239,301049538324314381729177168,3723878398533872686337485446747,89162127075855619837187561506078106772426585022049,3050387024349236269293706845795,285341177433676756256202340,165508034338052766886329406259382460034,24015403058946036005546125238115972,3525789855851890215112350801543,33183923690242615170442493933330058,3050356800613450073412544405270,2436534410725430145571917635351,27585226001109221282500412292341528,11419337388778886256195869816426264088528559899,295010370147117773816504093,2535592586705838537842411216684,61871822877515958724271194292014609189871693268112927157854000,11419337386788614432134644633703704642472386358,169496773129572119229611571943573561143,3723878398533530359980925165368,3525783811222792113366019252026,84415795567535306647334745246839349102,34481265074602114824066930897624943,22717170368644487329777069427564400,30107896902154591838065,2436495720228649482054496198514,284124281611710407660216180,1045415228786829455761797949068030960082805,3892315606715947087957032312694,3852701525458814919160260337527,4011157850487343594347348238200,4040868417629307667988055334777,3922026173857911161597739409274,3852701531657929866203388452731,3892315612915062035000160427900,4050771931744475763144120213373,3931929687973079256753804287870,33102794100192273748222809993125759,1260188561508044655911585185355918483312165798616964993,31885849523972140216861078991052674,1045417887567339584087673761923824240172931,33183923709585428626567723789524868,70157475927621364842152951620961866080333196369798,127614975214273275823576868114226683783,1045417888541014099398050326985730058035080,1045415228705749342203498732358870035996553,1017742977359196276095158683247372732075721683496017802,1248215940095062577611079356748982358867748341816696715,84415795567524424396280674721834377100,232140471368281353145556878,2466267943766762339862671662991,165508845783010271029999256279255359377,8564177683784798918624673400602329491743907731,299840317266700586930937749,295005647258153567938289558,290170533230531735378206615,33102090922442304257551995165155227,1388479678179248478311899987806571508801436,19959772942531243344146863953223581,766340220938502814888989801124450613909071593607176095,308312980876996044913450912,2337478651710892959462247145384,271842702662480281201062457225521602476,5082265909347024365172429729487232281520630113186123781334235967856568,6228783314758051653227638200202211861935934995940681719745,297423351251339651318587330,50222601286724268922277496239293318958404584302352594792095686,748375075474545556986264200239547564708832798788558793,2416686261453242209030447603658,2466273990020326920764349259723,19960198792695831695346800077250508,1822460534305670535827316449229,2466271563903627561578576093134,2386991416988733892787251748816,411052931922660649335398353,2416724952245188803124070227922,4040782583748739252703300100052,10385792160306032874743317551554518,28558900518836120564490359022723032,309522645683327902709424089,84044908667263852819730422567269238912854515523547,2535609513881012426525422100444,162184315222353895374032518914072780765,1312271049821390833731057080786521673441247,2129479336930903436314551295969,1017742977359174497359061725482584700300035361186455524,1851221156783989188807646457891859437592552,156867484299498984165461861715700359145,1388479678179248478313523301285057949343722,257532193477002053305343979,31436620943808122167276,85080734133488140559410610212701118454,112906711155224912099422375519158583611733046337529,257528946742000473761554426,20689959498930699746113183064662011,1328619227943653189255740617620301629366268,11062498240358156778966792609004022008005107711]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9299418446547058032073285727144312398811610511779507581845250888227097727099629752373323941024458527775296483484164783551109917254550188152200657135363165200545253064451856753323410380891591519748379288852386887142687561778979004074768802024940038587140912635302660361553714338665145474085335499246028212708336114755023745823895680548947764061311873791155014332931959438051937515305602236780417546311226702470912351935504480228147878912703362398322347898633241823746028309075849287362578736182204124238332490195353378597334989750217219549552632937755561826232845013133531216237499944330547098929771710140089955019014883639448485722850172364145324571256396755698774543144634977852646066305236491469054771472847000201543930783388638170903095088942565599025000583343040264378687827932129838724000054116853150477135240867855232342637960300081797106608532203126788545973436539291972616248965520096521140327764009366056068271464204592751867868667900543907309333542166535644959700496452761992044311565441063178202320864295674504411085600083289721748464346519888494868061741961327776297008447057982690127549270050764705176980490583663529508165175427433463183284961110445888005081368306364336538805559065020702616304317300473691026709735815800909494464497038863227527698031130443161003138638541546527820895025539327503052953894474804781512820527385517291244300427411688597035791735588793640734214063553975711569453846011592702647990784769350106697881639002142503897595422402222264627096767506904617549855088893340224153849625143539366838628320437024175472995908552782725632071854367696399930147962760814716666694482838911212421146933951852485339159722663847093264735697520218158289718238132123625884411616871740665316163364048469439833391917354989867037631444555317746934871616089611765492281069470585834254173326350907447558505588232130018344936157808477891400582559223760063954525412804291274527604165228568454757139566425294007526679439446659579152362178613907691825820424002893550205760119526878466211040570952364454380347689301661647538813200847293619184200919856042762231337266612086011294327112777046774357084048775091045933279618279453741930230487069274429865439770330328839346064144564295170657370753063431869054756116043231188090366547571356417106064083452863196763389216990503951940996809223129067998548700497283463044600400793576222978300276817339022186931605618532298451459893625824408855057048882778421958717314358153782882948607997072048947540218262925555546653420609867785773523247048596141976886475470511488044870222378592641912284474152293512381663688711136892374003067243900389608166491105607880616790434412776116803208544302635808949803426640586839705063552529613903390946744802176667673711294297288370264904291840224364414041769906675550740351035235523783580351502271724133746769944224517213556565577380725384451248692635831610585278627652749136534126384643710337942362325171104802170527271008589571573704480330947583103263698422765937505388387901554945698839049932308896413884156222040411556022617435405587090723921641432812082489965189494950335239820500821276644759369881069725216939861026316353065633256023413818813325877706915848934559902213726285036709408492877129242091763889205389272604361028749477370006948577091329886257215281359242037)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20689959498930699710053617974124545,93547211899800236180552425447189447659169339416616,33102794100193749559848082237038639,297428959638095574791594035,37635645818847963881540,89892877894528383754008434706515823140884600332533,3763492480381408787072150282486,22717170333583424789534391629160696,10225384981258663411031096485055040515461745436156066210058,7552712757988553242054139269704901299230664407067864015128,4708209471102550558317183157802375693465045580829874659624,17530454770452222522262677401504685756263604525,261208879300383400614846670472936857902,85080734054256347578266549795394036022,1045473720985308705425324419182185467093307,299841940706057737695699261,299841940201654579430203711,1339479017504862911887697150365171695231305,51428270716537943585882664531560675392594736523175405923770699,17282643431280419404746526927561045,86238811389297922294362950716241338421371178328406,1045472393785702450606065399625903396364631,1045472393785761874147426158728210519433561,1393962082942531727809469752223893293113691,3644649027684030510063299109212,18499667235662476670417514005668189,307104350277216626987245919,162183098000445252827989659291618386272,231611567839718433508978459704241440755111135305930500654808733130499080233347,1339504276001264583296413718627334721577381,1285033838635283191465581918871682717589937,127329077223351465054963781783677004147635086302773160786398276179564502130312557548708314,231610684362193747978496701366243392135821038369262676972994402394199657718271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 429638124859592667894956069060243307381269906878513956014055927003587826453622982632299633958421582109860922580068718061549413193959531768983683039456685461338747933382701642027483930643376897411920147034319357351862593989403833039360125174108712500576377050608221879022859586704867270675511571473051916261957650483009856185194988764630486276366267493937367988590003060182823986546436642620730819032621760307148537666646568482093785469874545894037288057099494129821818981426711094331288384365316122162753479309813194424954404355133924438988805370461737225138694270147514272151013198699733616050321671204563055424469161718124054312904638208517465530878389334191289019299806600169702746251712825837275512151364601602776286765766063910034447890977200088809549871374379996033410522619424318730427835163821285258292554220702452062647697123770467073906954229461111640236931119020187050707470235639922673865267032460109712367167465695895418653059187629943595390997447320272792667470136425457729111141759589550309453620025842169316562206898793843621146063831120222952548164862853789514119187598634348209943535561211934770478564315896162059351881856525182577060939038709801800009329443629473563861573450707923449640200825597529424261634784126385029211809305550282388962959927100174117016583484024434912824504817549063732751187557555153696399135966689145334611690872845645895479948752834016308633266414776788759935771195179786340730609551863445006650631115316336529875269501560541055268250885298061356113685997172798755023750116830168026492975841667646510073886299417672464259796919089846767322120983805082186209137572767592468877175887833822963016001006180600568892555352476598610030297780892451924609322701216632280522133425360481778081669494973243679675569763558799940804468693255361863276848780659607797911925364856120528243599086013913889730132458598332682714456177587711679328454609630775998403417092078113783142730321047340477296504867859996321453840169595307365593202245418554379258327202286237110260328607535516157015056244785961651457398533162308336483768009298849407390539759324259388107876542862773187303502427652942892474696378965733215909185553909700539477815893811714779347738800997987550099033208456597964472475845802325226549942878982001294972912108703752775734548726799495961875963562291128382290325110963485679834108367384631359622316470474152986237294427123071341416231656724730178630992042451930197564265885267999395490839578676868912463973103406887718438116544416700709962081448597921826411983179348372737852331887203032158577038776910326655147306624934613215077008960389437616814725951584075628721501260867813031387039207551975684910901666007235912913444579345662981712800643259742105582152866583505475031247700130278613014127877691663859395135720258529645386510965107671062519141188041976255294456616933813660751203723134119127387592779128209627508116625903976930129060331197947609002)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [91354067119956082508075853674934561079353883501073,10385831793732464303987615941829264,1901694739825431200315106927249,3525793483219698919139366249107,10527198677854284481817494464417432044748939926,156867727846897155285727877211539645084,36749301304219057398429,15416453767772203485967539201745569,10304702135968403554446448228344484,6277820178908622761611310195906516831178621951990131761829,301050276284162521898295983,11419326497752872585720474576190912148638016180,721434485042773687612369661152137117167085840530154166,3451261551041933066933306007330482508119779841634078278983915381105339,1252388663997292364165018034930467882410685,11419337386787721550499371076698189654020072133,4107749086650344137,2228535091960331296396007842506,1901675397012191247867096081099,4107678717906166477,170161387127454901184569965761446027987,20771653642839366723682220023751383,1393962083348110575892619962997336149336796,4708083741402883973887598672355581310444738352667408147169,93547211899798242338529032671863735721818423567076,93547479525074178318063210034901033753331967730413,3451292827079132706736766909432776993995104509359435992299665514996466,170161873984532899022122862797308044028,1634235612810014163531036533503,11419370059213156532940099648175144397663380233,160191122354913103394714178018261082896,1393958760278249887178221021078019966640914,15254224201504966097470271701951254,3783299521305122723869572932376,10750244244124115613556375569443665707565851418,287123632921345231827787419304745280289,1897368295681047481583456856099643779629991745225482181470457314511255523937919785,5493038751064798616427832187099171695994821869197325149007,10323464695874080297966032236394444301433887915604181197660,49419132258621982994000506890293094917042192375298254526489437,8564145012689565923378682229689880355033719646,85080733895780679736624040538289251172,91352416853921026191328299699369188034489348006758,257528799204034895367742313,297423793973223808626893677,421296576054923470084587468594856040290468753137465964536750056304,38569651993259867140055409773802149925856735255044244239491967,61871822892486851593758514216493725713401665331351449774531477,28272977338058524055759898285146718453568179896055005774090382553169798038,162183666145628870042725544627421127576,2525689058864329040497556300702,574732601542172836364871418992261672541631470937252774,28272734687019987847796155911846297409713657816148578645184921364591453113,231612230353375429064785086751556542211300458900731347045600263855821099377634,90987041433698599781771095712886554552058494591972,10304702164988673883365509836874725,9220223589992542253722355180818658258615737640815565251562,11419337386788614382577145706029836115950707691,70160464690324468463328266632696450881094259057647,2582550354612407523651315144834131243931999071184519778964786614253304946686854457040280642974506544015086006215497262079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 124887699347609382452524542627720580655757277471434268031914046185295660803845879112874764609271203901324635908542573406295954587702633303889079305674782644584805430728787525979463854148641287985682851150440319945005285452453025729441623621786436844584442121221587460630452163142391302853064093517977836582758653719057362834319501487614298146401847816265875116359982929740386361563495003472527960852446660963439664191596601130581513369348946463545494951268799783908951688797203884894467495346004073099389926793812899047754700728034194062194012215216025855110860903969602439656057200409147095767508246753529030030261955892883206358916569648237850371488043037907608729831452896950484757870861569565388891640452451830051327929540477682976053498642486498802717541606939814005062766142672369108987091862463634319506200256548655369021131769975369150868294000556123833091635389354471662350912168434239999930097021533064752907706838265903154272801983362023466510203444834908118433002025585043750108109872514505325527309390131987221909675325516869339261092144948453961032616130119417899831974405330245477465262303356493814001909695102153532519660946904954403867858493481114929013084047205194679683230697990443476526616193893326402941912476407823338648634439725786532031582909690061216443007208753401243756253468142625502374742001487205928711520530814017587267483881634884585983213992600381578020541531878968454609616623265163275394299302078262021452103372330265646978647780635044650625591180905320334644480046537607992662923770507286184019206794840286457809378372477652693991149174208599018172884297107218897974709137380228391139599064616515342242053044261067173341719585647610717954767049262209892906692113477377630718848077027866281678246334180604507823472540808863839083406306968049237900011216912141962698000990659359543103875468078937717631771578765598854450476111897321411023112335886142906226647334291603396007205725766801887195227239957756602842666601769537638370513375274857762040602715755316849686051529998965930808696614320117432623698589440963935026856848688833764346527532091936486222418148710117754457720114627366695279153931615445890912048124051514170282876651678150744881304880315911893200337698700949377862288293206246875344410773330529318518839941576305330926666110265298577869024322432711397227402522809686360227446558175487130430159511081075627249294553960942688567179282038945007470463362646372798219574048145718925883120687609224256596350676744162377447504793631386345108746454131261120371161499779915809841025866494866805578855352297254337390502051775278060121238081029730170097801041653567819656209500846808862757284549067248475577103282464808855328412645867240794601384838014382779980963733376121397013442667804467033507729677889947187035144217249741921171944355024600548833154301319932298861289427060929358137472841951256740511806273237578127243593930583798537998140774040726758780972536181286359329193675635411711520829911993532202069898279234382865218085529226127576728013285659424224533320298391844734834024554717541621269283706265758)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69999900562023470793144481535668790081672248217911972314937819061705079843689872094211657955430671368,11106816581262036106173229457139471989604361225,37783526016212301489280,186766351242962945871931991230641742984,2535602251323164881062425797780,30830500685095894815801069962929413,276872350007501119050228999,2535592584787088897419703756044,421296576054923470084587425034059640580412371803177127750417688029,8564509849893123591714876297936578476693792222,22798696196238291217357231226660322,3181589681366410981888914194370347912220236139707222549732679188522494,5709649635917790462455863471363349317427963391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 22015609602911105851123716696538221089119657990741153853945558083924930149256242645774510566376686394053543047715946490475539454318278606589811902369543007470917866556583303575188435846961694947317063228326827061967834847502493527553371402056168362039525809677557252329144439012479352449239498820441251361152699943549633804182285823781474693443266020216343766345822108397757288113892929146584870425611434707901423654019508340260008996302390852112945208363496064869758810143199222556780952659387276578242008578893563316229793810892834069316384035544602526922866314467596787886152622238236365766094967523197624305164468340263158533845271038086341409968124846895306642351925845457757660493937422689754759585432931098876886767628763737726703879578331996752778357934096247969451862094095399338046353884667119962941548623522476398982244485564017070932471639520379099003716936556826039633652687553839608000795597584531157471949518870017636690769901713739114330714429757549176698583225534521522290873862085896012011168649904670464552966305987801134243661886504450182125784077270590217424172852925695108505757260330432371227784297044102628884115722053317916008772780652337247943594884227416339139795063844536839330381722600507322234869264935667525331366292023589492143252986295486617523455556579074605123801455841152331149654395161468820621710325862513053350868800367702616368180492406009534983578255247228570941832290151677918509018065046737478701440708024709704696595249239779006091091075591468756601582085855909956858120965416129970494117566235426009652780699386136586315757424750031003282395281801912637164924152112334508711328434796861350010038408399138991405978317312467417371795313723458227258414389790365200317213584355342454997798378815049464384729667903504913256511884173559181965722525348516434008941576253464735561106865306317085560993633148909945637936958797281994785830547188564394638488237185053993154431296756023585361078800956739291781036760215987016623545522954886573157668147470618830856663922971909934905804239284015484377956448321926970281654412928624914390576082176227334432658567768356325881896808790310184099733203236495303433763883048952102251590489175073077081885125552502003455183979186075210298324259933916974548695192098630909319559695716432705446504794080132690582136508440807395838806680740977027859695282418120669520353396245342396889829269989805909112874298264561646608510417304029196959800314970419464423154020100959747707440934801794471719473713853421133644676073026389247581358405096468126364359714797749993784898970283223466483679443298558456127870626337464754609427699338492459894310216300882264221212894483912386624596939208818987702065531360682407852655844343781028370759086396316657348624816005493429686916458192156473088759511744541548518714643640215404797546358103494934700980195545467212689593267124732256836892807957141)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2387027685648892163385697052340,17282514685516333725197937416349369,1393962083348219533963760292871635090810554,766340219555856612580091166349236081004873180236392123,766340221161510266874296032539807796635555208666982076,766340220626292382109561077142950558091994532523452093,766340220893901324491928554841379177363774870595217086,33207976850400554952384,31731696813386354173633,305885979580635435764917954,309522645052762382226630340,272037974948632716422620869,372358007833314454061360838,20771653705709708188312414103545543,301049538270257989645084360,19148862829528684590510480895780553,259946060457416992473523914,1257898213499882300444222695115,154207811155368126830118547035684611788,169496042942969776017127668005491189453,170161874024146974818928713785924265678,1355841817540865734381935587041538048272080,1045404594313766638322160378827955897509585,20203696703488673520364641367893714,10385831803404314033122381105374931,22798626846204369433636498041349844,11419337386788614214217300805813858116409763541,71786750255154611560057517348058441430,124236203214690940100156617822187967494631274522327,70157788263299990480607509934066420204546237343448,736403917659449070209781340338796135266901747587622617,620393787762087935201043542103521454606099839816690817199147001562,20771653702081897117254876334663387,276871759963927531099924189,2466261898843615327814699460319,6277859083351457691581541318944455848807353498890870367969,70157788263299324487405764427816379472603009722083,3525783811222792113367361431271,290170533230540537913681654,2387034943336042646653680756472,18499419642818473251706704196445946,270827720116710870238635771,290170533230544937033934588,19797979183146072394007623774643965,20284756965271809218648416914843433,155536227854777360888154419647360280394,696982703330828668123036808334367241250642,2466248598592465264361053759403,309522350427358332196890612,1393966071762314178257234696002224296830965,93544669299027679888548297871227860321842236401659,1328614575483468086343448283143551421949951]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2338065803411635556578056260713143144926013268773361999285578148421935381237506120904806310787420488835067827404458511238427518555790242274867706906414366505571667077277289443754798747414407021867567888324326500642967178844054826877752182313386452264790178949885105175490493325236201730693373419845009756698240171249436318999849486175875043355723840577229284114488830699488689197662548565830519000018320081003547191844919999115512153904318658841259763283055836827902974595700847710764994837184869515413049194606033376512166643676737003044041336414241407650788414442441715336575341936147142204431449463017139453827166305898962425337320505207914022040110574472375717833422096426833565379627676431636907704790883187319597720276491654380404408386937405057528694872451641648665205195484815982186509396817415932570453076251644720133072075925114480036659748569953922943259613992940427436917301437805750597643023764787364630650604786544027324258125593773039870221445182042410887279837458491313583192391110097218752034478037346805870068488665989271474057959081089600536271291342744935127071742773755036013425561509358506205770145065417604791504821266428275991508372417243002784716847951661631389391298557424857338009070669685319142731745987481150908811850495412549834135536095014703154763370888316025655094807799401354612215873937577463253491342313530218197383538844533005663552730374985153237119283857109413370077335002347536316630953978818713667131018773421078699047197723994537826410307313257519933740346700541575658123940840421622876806171938697796591999097368662205051903433274183780106917482321740040630429279411458957747932111590752767006917239495025784609658335981871680346662806070199715486351876240822652340100961246846253073698612904802435301687456872849712627593750740279903369821357083090073273343409299049000055429635016885942954314837040659024946688849910383631038806903697413790202087519353671894038441342582559537677516442693229768578269846628603694636604611845993272944226379525347267937415137145685423012976381145466047442700874751887273271980574803344651469099306068426515189296705069359318759582839468684062136571100615149861803497348413932897321273536412957621444581864427931746309228183107017877769891850630054409166060233233060774937136898190559818286609056475979502865881062277551767402916938398645390120922475318562182520157385256534502557576224758080453302156449469785607619554560509380090996779654485025476715112320216275278772026040455964309575987385670984222956059189681954000425601593530635057897719570938201632118331199913688835380346279001478402484184077573530848445484942604235807438697764900718890622677744537025506616719576502071414584832534906725757381946943789880392052038835302976310114771172439387116115897075902159415270266874563051263537000130645061698821423819744769351156663097847167563054964536921816485959064085765943872473452244347397681729178970344314794055674049868645670121485644939408450104798707735610317366600268349319323505166100374857372701582548233718636824981586367801742628134422453271998155873227836668769503969186510302689660013381880)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [276871759909884330202277891,3367308141019678094922330580999,307102579389785554091517963,1312271049821400737251371363850716199266319,81756933848534357692519516704634185747,301050276302181319259105302,20203617475326897378009158395111450,2416730996874286876269943760923,1017785366616355736772189087924638386875330014583859228,2416739461273719729719708133405,3783299521305122776650426034207,309522645683363088960825377,290175256731939309749282850,299849024472097779043280933,307100218206544119268911142,162185369996787382841289490529268017191,301058836564314606005332009,3723878398533872699523302991919,166173297392874088971662289904080103473,20771693256920623927917406926678069,297423793973223811311675448,276877220794718876200478778,30911660037695417774273935373674559,165508845267977643415492144741516060742,3733733552221550857218802591815,2476164204180808097878546819149,75530796289643645501041419242022050432483816584373793496180830,32026880723170248698167,11151712103540825691087999020226725076443998522,31140950614475461437755,766340951912530382145509490787011340362289641499306358,309522645521136743473457527,19797890041791246993900453969013112,2466271569954772120498770585977,279289906697023172663290235,3723878399419406447471489755516,301050276248127125394172285,37783526022810445785473,30830530399284500837738257286867331,30992789678531565876401078630066564,10304702164989264791711600574507400,37783417923224175552920,18824057038719933631408865756588441,696978715322273208254870365990496103868828,1017791214406333026447228085247235521181757004785002912,18199477126408141216500288240086497639870114210,168832158963307725216412276643376146852,11419337388782212660513435393525001985913268646,34156647478486546852604745595627943,93547390213170456800483529922166167235670534171048,37634745028553745443241,127620817192044119705560427697861437866,295010370147117773814409643,308312390509119293929662892,11419027014041464830128130486630038446575364525,20689959498930699854203972167805358,2931641501136716870587984914863,93547390251282081895628637830064123268028573854128,20689959498930699890232769186769329,276872350151616285113723314,232140471296223737095268787,232140471224095774313163188,19148496369050663838468216095910325,19148496369051549390322921769413046,19148496369051549390270145211279799,15578752650219602876309153001122232,19148496369051549282183754154387897,19148496354543554003092665999436218,291379459914890260707158459,232139881000369397924506044,232140471224161745010829757,232138700336730668893874622,276872349863315540217833919,276872349935443502999939520,291386101679608872731814337,291379459914943037265291714,232139881108508565539531203,291379459914956231404825028,284125905177403645358385605,286543756528389333416552902,291386101247263308504246727,291386101787695263788706248,286550103253245176680163785,20689959498930699800160776639359434,93547390082502027902843159952230317981871540971979,232141356848038860350171596,232141356775963674126199245,93547390278504671249303714907134091862570030770638,247858129832294062021290447,232135158129456981734730192,93547390245837564024893622414650129549120282470865,232138700336664698196208082,276872349863381510915500499,127614163670267267549047601204593568212,18580925650067413773232151882770901,165507466064122177102690134454095456726,156864482255283592413071005033092753879,4040868417038939800034238015960,3882412092010411124847150115289,3931929693581826335843115084250,3852701531067561998249571133915,470300479181984243061500380,489643292295818309856799197,494478995574276826555623902,479971885738901276459149791,153831611512212482411082175946767392982442114099680,158193710270875548176653072965379172833,127614488228435007823202363516091771362,127614488347291760180426065305875261923,19067366730638566166198817048111588,127620167996461131911213189365128112613,18580588900150926130054084406159846,18580588900150483408262286074587623,19878663114784633073274879135328744,20527700222101043768928236849211881,20527700222101486526841191176481258,20284311306857666481753824161049067,170160738060650326442367500825853831660,766340220135675987741887368035209385191803725265414637,4050771934844069234673156008430,2327604149305917625493532060144,19148862829528684230178511718328817,232140471224124361615485426,8564183137609780821216523978004929134839245299,276872349863344127520156148,1361286996780007029904142902362640617974261,2387034943336042589456795314678,20689959498930699800160776639359479,130082209889251756783755057323176353404050133821944,2466273990020272877568820816377,295009336624980509334481404,1383073708244919693518972625685463677938173,19797890041791246993900455311190527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 87325910455989949763199778583744724647645243465145175620484707940286137913879333892890360529510165586920291901081972229646796290950295461351983222392999473554249915594770618790612851030336618675064742856010077595025365432446494095108496174004893960655320446791544130012252343736241769812132635096192176322253839962708404301621692794021123512746654280673020037907522390967955354296753609438295569903903940734983401100003239712488482661982833073492316079495560340901828006157587240611383494284549264132567532451898327123118416295356254820516275382452878112147736183430050549757510576348867224549572655578618513239855442835123850592719822238948413040218016193895578439518867969607858270609935231634775060033513446418638765736458441520008679914582319707050464202260066295700936437490158714045129677568613010250127789253179916352503499520554945327218333685174573325137709822161515658210907650303323412835492466957150514336502189184606921059087518436756651110400530887946260135183550800899976992515576501292027262385470579001282371021764263675443457581396088568732559336997025535510384223471757075872545169802217444918669706929476218516740123615315869557551854713616181076666934137226307457133430285695797445954227008679426914497149570099692727938461127602595762848620463415818238946780813697097630171832172967100214651111917887915613830034067076630429001072981289840666154572635733258196961978195467912053948669656567194274863023352435837693851631619957071069263524321371888690341365016538776178628396433199484880365408013391114504734621072033302540533545142117108373985930366012919460317377818568630012077537148180376421311997952508355907033626379596047141744170714628683986549003854736036262195819510465207154896449339275118713241254472979094300745786315366937268610521285431780008502513325663707926893389257178496014317418303960773574303183269294109620769520107474340982506744026388783029097361171150701526168711143299219397644634496636486366182020261565983829838006800035353549877343542348989799380322649944713888842485323198427515198429782999461282074506520048604425824218146988055381115644582731723031826981397373237600027282055058332160956747697042422693716951827972372821806975624699691699352581827055824918303932404618616667948223349312112159589291784034876598636548500427872359264735682676802187683721594073615728288447078407359951727091999378411430722370164841764642202237968888775368432541726879427435430861460889643946931418204399944784565529569867195473858297617292988531695032866042385996762491394910355161900931504460294709981858347507713529144065114059172458308420536001946965510449327286632721820382739134601162296608856400339314422664547206039511403785354870418781913827019878208453670789959414405091655066537245698230451666655688579890495086877890306499194386769543061708047868340282868221853726455539330492646466583963182932871955242806539133951052741617630987622972382703109817046385543499350782117608420569631041398112508177891271430992033508324686736054697209647382048683894918301029511331920693005762970226883984741810047800287180182769256807181967490473089012694564759640835400522278441459081367849460644435913943799231281114913307147721978639085497477085849844749943076871680381558193113570650049440505358967711515739282078842946738269545937674748127371398871169027582028776539244455662214545594309275199459545379668267278107934275196718605934978516628276259028254342708419354132865013066194934323158188133)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15577900838654786720336648629004801,493270070439323704448002562,473927257325489637652703747,479971886423562783526234628,470300479866645750128585221,493270070511390095652694536,478762960676014545556220425,4040868420433627166531104287242,18778272889674375294321554681001848232334666251,3892315615719255397562290448908,15577940457572337426774320805456397,15577940472081513693895267054529040,15577900837447484358381668963330578,127612865457386420790940138070851332627,1851263690213724078240344193877598519568917,9244587835104583728328996034019015050939442744123271555607,127616192158830149749253019072460204573,8564183138939333503914941554267785297096780321,1125496570611650429681560683874184970613378456862108195,15879176011871552341766974770895520158800488996,2416734624242149630103517407783,10304583307029900516083010196449833,85080896432399606900838214405924563501,170161387038323221750367610713436858930,301057655846588688633408052,10884026937243816481697589070641883358520158779,276877220668611490638080572,301049538270257990450391613,2436492093451136588376252820031,6277847119133679091477527173811484790106441506245797915296,170161387127454904431341037914886777510,2535609513290716693142194072232,170161387127415005894634888052086942396,154206026224086379454813632982305614526,19797533476369583633666135802915520,309521760167592153471822530,304677643065920479614216899,36749301304219056384712,270827720116697672877877961,2466261898843615327806377962186,37634672962161467304651,276876482852898336198142668,301058836402119036642306765,284125610047548080298371790,3763488853160849721467804199631,2258229936867147071064471415504,3763492480381408760679576808145,34156647478486546852598143961934546,20203181670861059013253103628593876,20284826341901213554203838450346709,1393962083591578693910183804891782958820054,1388504933835696859775657761666870529108699,696981374102783355931824569079836967971548,8564183137609780791461230123354799455544847081,39881383658228796870613430416479365866,766317930897634753645607996689301808222414841851063021,4248752881947676631532667874030,1285061754857133350783461382845347801737967,18199477126408141216507542238104314765246376690,127621303969881861490954196747449248507,13203641920893782702312004390577990345501223680,3783299521305122719464814521091,766340586670990878754518546505901935752394149294254858,2416750341606096287780224248588,33945864616762796944143,270827720044578493034310419,309520579377813059704204053,36750364191117461695255,36454369591613561252633,305893801954967178574834462,309521760077504773130824479,34536232493511633546041,766340218976015458681873379395212233983882869187980094,232140471224124361615485760,20771693319792293486003939354618692,20771713123198322489190257431292748,291386101481450489127512910,1393956765138023519500501265801823294073681,301058098604442271745059668,170161387157184810844229640143780195158,20771653705707346554660436861528919,93547390153280760222398360352612236327679328955226,2466254644403037800105506777947,766340221295494409813751187732147635881794349403384669,1101551327785593688363608201790915076227874109570952034,9318494850471194658385096193285543123522896423430248115045,18580588900150926184169847702039399,1312256427664400092339601685364541881330536,696981374102783342633197795423546388786027,36749301304219056876396,20203726411631174452483617416293231,2773112635984218767575747275633,20203528323086868904244343497304949,301056917940763960295828343,1901694740268315196471377931129,170161387176995478250344712992152628090,1238070616261937829774353148795,20771653702081897495618820637731712,1045430516531611470137142120123205565819778,162181394238423256347498125652395436931,301056917670499597967960965,1274166737589682273321733859292215231523719,291385511113582564570311560,304685909207006681147386761,291386101679666081696852875,32470161148235592412045,17282702857239041453145346482252690,11419337386788614214197956812252551509120068502,10527149665894360944619353851074914579057617817,127614488327484718075958299018947341211,297423793991242603572079516,301056475146855194298428317,3289483776113794916867148972472856419901886192824841225810683182984098,6866253562329629153639882986821892024511872683933952519079,142243623378374543142021697936866421672,19148892559436278196900187464543147,6277841128439939657405838722354889598649635558092486650796,278086146560290307428068269,2525680601992122576218187901870,85080734143406167983456963770077588399,257529536695482281176869809,15416493386689754228425211498802098,22068024277871707647563658317736884,2693845784153945568554172951478,11106996253010550881711366752464679293551651776,1125538957013644744832531775038627776122556255750990792,162181394238423256199924188455881812938,162181394238423256347498141045558225867,301058836402145420894841804,23042055352555132662802367977925581,1393962083591657975272223380819492516932560,152877447344653870125252154416424823761,1230588659846763778770063463897518984014802,1393956765137993804100312750860609145023444,303474916703537465730804693,2109681967413458076209518750678,170161386642136465275227773209457732567,281713513864487812422708184,2069001871613310600236152527481607106997210,2270613857345540795815612733941257085955045,2297896008576269410524477959143,10883961594388574323194604679529636671127268328,2268138293475400806665931467756,766338759838545703526412449490163313633156775267412991]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 242256061535149344308457258149899960049815527655303231762258001712033827309727560496040499618167718762577631247685290837363933760626984841774339007138140301134284615398598231204647124236313425329281562923591523732836578818771230559327503368373855018117222500615774186790956668941873070540911928530469345921969788546137220404555745178888054248082497674351594876821792735657607632196049811591400944265635511770512248014762148624340701385170344842573300298973078903142234765060169204108423945998616435994100704608344740057111770986425200543680021591694053642540152901757438586379581116398912622804856565901297069121711610761913737030512802851377178728991265894305255641963374775185634476424072614706193525924872692340914411317660004139363529345728991885743143386811472452439229091390738943570768615277531172447994899211964147521798839703676473376887198803952970215921966167566202741657427740878692114852016002509676057709428005740580074514463703335989168827670923258880475420937354324378180547506744761786899665494777659316275741829291181647069033056168900113494844036270109582912646634166192450314840239983859838003214423836587390891764991341914539876994021491049580760932564638379892885012895352075692728893799406616374459537518362416427532763861697378668363333552747608094343704144752137300175097308284687531601217078477244650274339162080170089479855144830278944536716201523107087048538293340601203448079936968640848554149581149736006707915983555135917345113553420279295504472353267343448854083941209440862449297252794829204428928727143365899136594625179821815693032675357476874667737016674790578209949707671784643500184000755938830766025013277567884110971420113236973657353630326139504083867556589867998244510313040176192102288318275636793239927392918571946658945216023651033969167606742418878998277644238135319507204632456622675755119436921920454292411580892403743842707668539266583783613469518491116369575051464152520921851003232235606430128928407398526505555217794496411199785844339540352680599881123978469286591138346541893934130578351588058227103643330748481431007570382102517270359256749886472102762913422166807493362677578460990049397452479642362208005074762333769360977282858440695455433206788885590473271124303576991816722129794062086996794557261343388643859069701044184201411063087458666766950976082220703368541159822044999114990733318202060848910673365945411443356284484142846417710728504350483212900755584008646365565481581007384334351412540717084400689122984844876244600381893174707087304906633178410381722516583235523791806418032650304638620978046867586268762682142309912260958921545729623596376646566574982987624556980590850975151287919211156276753410577047877157698765556651002051084881018344264514272749952134045963357164579796628320830944243106474299762366882210490321509116627281637434077425990851026995507751833525280905963095985120555076350383819706031339079193753790632357458988770518898289620774269101111539209859465989055573280463694350551255403717141420120605795418014774597451890710282479389945452006358131875690944588528090832120678912185748170527486860748620633307892177962789609055382148350321525043489964787924632463855070218823923039881934109708397821987684253353328677748590979611247533146572849416886068026225463359426814541596959482622481078572119590608129114793718906125801680361146382166940054710878903051993897613214550312613908496126776427816049183381760296825093148205142432402747805260711315986711845)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [304677643984516255467875340,766338759660052607719649245198100609962884524434959797,19554540751509311605379132490263990,3763492480381408793662777601464,1901701994708388323206026898873,84416120086082918526285916394553650621,257529537037775644066327998,10304702164989707567612562447838656,20771653642839071557758240893709765,1312273709251027210730677998849019883171271,628656664754946093489219223586450998534108181473647518851435081160,10884048715315299421755620849402289780759604682,152370109874884239084774085699173937800769054879181,19797969284462789176591503024598478,1355837829613123006331803457340462128442832,1089031195451081914549997559290348968095187,18778272889674375373541249253842253452978073054,70157788274191020145398969271999846500723602664927,10214977356039682403258874383018677429946297837,2317695794469326204028762205678,150218342266450655259886865157568474607,1355812570873679042890414234313295125687800,1901694739825431200318865026553,2525699944805182400079638375930,160190797469892919070969850940714528251,160187552195214980568777910519934103037,2228558066716586897893833420286,272039156062756743654944255]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2832268793684009098942284501346544124794098533554222612351551112658719119788162500072944076714949473277884618692998729038777140081066819601074070823122361247168517097201224270045140946101521261718705364402729251236091745996934489308416334890945253444814073417267826315135798186012980281729957147314577441069087437834262900678349270080591113578486550732395284791642555889172038319652328492489151161850589646485518811288148131669838401270669651648945540487545737401829219913269767989064500709929559551278574054993166051380781892004632415478583713095069712336869012582623195484650441335219717504277846198299486586320563852148586974884503316313642931850652076761042059172428823248052341424307608626859945906425994197336761463264835821312740384866005464443860947038843995160558686789020042189092906569962685085227211047812171770378264601287746076423878472482509055053198504276240422206092793197210255173415217481998221923438647630156460034670081044967955122564215109307650138037291245404372645551823498818344986377001678353198562486291609069147462099151919704583396011661622309442344600255927117441914813988897991742689225445396860039997389268746157778757549026313411552017216037044666451653124699929870276920920708248881645269102861564772698528820491488148760727127392995868368776723064967953071109945921495897524518893696787341483190056737303307854013282084132738008978096795805017955558511910101707981770044368409522324562840579847557454963836478999469919079499284626241789694573142693734463476859706130615189309197354303067630730944418025295082208907399943783230883427659415396580367533894410321113847188698470331601543708300275773376465598797008430097062262502934113330896677372466143277169780564978176290829599872716043133868345417208834765555063279157512446323807100805859018290158488709703318065256677836190036910436318660102192881526863934422715163501932800456896904941128945028854968595153841208590538270525198287443447804332978147715348788414937552241101779188795704296235005040708834844240522038424114921762766310040270388065119968928333313180597218475987228762119981055117039013366308468813829783412811598311453066878749780273694858306870251516471966023810596679233835894583694069404082272339688022659065159298665957254411957261357218210601312360666169246467398418669972194148867032348394207988823628427161775323437541611314610239346871417346352061404045576049288857088977289174259446474799479133229370995533100520792828646012828349957045800027723416432847388235752597601763842398158941460362666627967521361480980456572805684427062587235838089053132074156274073704541754107196935303550964694379598928558079650781093611430749262611513144424314164319896773877427903702326211266686098546229176610518175230824030560424691719965034733927866339741770121394085470512499704115062237250731988455239191487441034655269984407315679853677846364502505434699539815487198769991253812206874620846962178087209677867307978771611870508386729240778)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [19311191453972050033440985976942082,20771544757314843923370255388257795,20771544757311302148508103154347524,232139880567951265929506310,286549217142820971910409735,232139881000296830157073928,232139881108383221213965833,308311357635548745169907210,281713809678976314161245710,93547390011720637046127104576748394648423935946255,281713514026667976542924305,252695752581054724116065810,766338758946249089618397888305273863440425342810893843,272039155828466208938667540,286546265663912127779319317,232139437828081297414204951,275663423106890615898811928,170160494651914738938953383382495931932,153541412285623506918211351323235855901,6277847101230105622765199663168635968217132352472093732385,286547593829342485469867555,20771515041914656020922988876541477,162184396411409803908037656135575023142,304685908342177009932185127,286549217611371267902942761,162184396332156248638394712743722626603,11419206703736585868947532676568262677182295596,1187040492654556085497959154766195446918701,18824344281917986357102609252232750,127620736062405704656156827960338689584,281713514260855157166190130,3060299011276903786747347775028,170161711735163216900501368288514682422,162184396351992309980552058704588975675,305893210848275765781343804,297422760919493896913399358,22717140643576434645281518821977665,499305107032317927720136261,1355837161997308678239088634889386070126150,93547211605759048801142002520640957741207017926285,232140471170096582067498638,1339513581002873390441858868240638332120719,10884010601031585976279825414829134669454257809,165507547560195679483844701325791080083,1393966071680808191562837427456962052107929,3451248391022917690641311352838652550240352158209150650162061947874977,2292269639852829002116023942870511641341602,18337199983697589753401932745420599,1372170050994901727916611996568653210627976,11419370021325858296950643397526559475463270349,20771653708127116943552117815128015,11419027014041464830124499281952616868758859728,127621060650284005725586764279739461592,1393952113407975449336742021051266423467995,21203890422931499725410845795589139577529958489226507821741099445822042099,766340221518501861799057419147504818608277964463190005,15879981794534246016768871122994993594467233782,11106996253010226353237260393360854525635080191]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 9505426551311949859808542403728532499797048646483492032391547631132932430544441817052233701550188986068972801251027941459017254749967751254580574858932726718964453736816458916948469457194669896100987688279381066687490181542092414348048778143773934076673387878496832620514116640193696465907187975295108335747933892168050183908518835034400325181555021152995838012162007595519315009401319216015145374791897270182684807285493685461777158085272932562737581701738634223472065782924966495278153238446814773178364061977043657898392132328539899641184768481562476522196803183336852500750029807313522667070566696743580683836281654494344855035605025596823576503424525947010862668242413515477154918514262536003377449929734566471882262915432304803923643984359453800366338231392021471099167896221609756952730831423402989166505398735027691880314170153042318856582765911726230288071173279949811162092586709195370530381188321225195277438056573744055592352727521214424903100251501074940244779546491804896193556685564834225117698321630412025889863005166409964783956645738008903490964543746987502570881399574134840842488796967403402081864396295216341979332887248227532478652090256903782382391509931383561619503897438781641970579297818630672081487871155001124995240804092430191314766436787902073283675544735615393620266992552359149160612415857692065898751068708087020820630750529279698508247971359556466672410062953543026568711516777531796623341971767568610137949821931714375414742239360793727930944155343801952805057765765755413216170600911173017803516596509816020382208674491564820499950976080503961795005588256362975574850852232492459940291359198305081267437599476032992606673756299449607905918878278930647254992232684043565274007850730151106427794482060448543978708926146355295051520987442931901263763061702183706135814667123842430117528191893256489611937861824744311996178018127036559442218513999198588767640041718868690185939337003260196469860233925671634820552229408378419060822321995483606886457285626471266596131531816183852741987222320810481497026951942824438375302948622573938043706637375177246742753801177364833429573270082824126897093610147100700095435196557203877280404328038401421628760133083096016478042500133331876128239504452571033232622352267646393269623282821207502244952408843617017012188471133905221924059573117159443973708072393765351959561625700141923009508663333846568196186031014750702479494513648212892459157459817262032820288773382817314160459175775681419775948316904679907780016428591792493625230022050321975483196504786427744922069404019161426756850763789382460727439150838594198096694909448475116183309952366761600605622212030330968897878788196207182505084802224494169345402774680380175818201387370903877577880116473712583706031010112150606146934537371756473264946731821094859813609220545860254400917992501610876994631947634084651047039085343094730390370785907685136464264580715521639723157051524111370492912410238735662162102633318248821944566192196857473180781312250601149775243069076164894824013144998452817222761349923591652843766441845373622881490956535904049027344009793488532829859416455995848224629833600694211158538706698258468545881781718010)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51428123552052613465324875785220935346271095078028598578163712,11419337354218633886858150914663298063805067267,165507466064124594363943468190943686660,19797533476369436059691555893948429,33650320221073265668144,295011698492808666714124337,93544669299027679888379890864201063822885798195256,1938375978011664104218568106518141158895685,15578752663519410403676157642158150,11419027014041464830124490132007261738609061959,93544669299027679888558197762846223136488111910984,766328526962916811458527611266057473085425383203844172,6277676490644219343816690564140722118319964473906409943117,421294367177234497804013775292763170159652720498155350952067903566,3451287879114850206229980486880950925222459663209903629410475711443023,20527700222100896194953656940245073,36750039964923468755028,31436639010990706176085,18580925650067413773194781372985430,15578703124154517507907668822863959,19797899942890167070114329367949400,18580866232573486287597350386937945,10385831804610435425213651778187354,34156845569445014745286324091760731,1328614575321238522494210215934316895023196,18599866928086454966403086633127879384866140253,236630168445999530354504638092465025118,1611772695421317111137172450790784971354207,37045295905904797954144,36454225456618975277154,37045007675528646242403,232141947287973219868356708,288961608239590436782485605,20771663611648758959769265593397351,34093708813911246155881,33797732151842458153067,127616192297516913063016737640993960045,127616273427155327669698433426777747567,16771205821806943858885179219539083035151216753,154209028426805252017822859479105679475,766317930897634753645608135284178938185904135326314614,766317930897634753645608135321659770970874925342961783,766317930897634753645608135324078212905914542398025848,93544669299027679888379863058907068564627486847097,93544669299027679888379823161403488169282404921468,766317930897634753645608135321659180675064566637310078,93544669299027679888379855805352150876851364802687,766317930897634753645607739143363562850997583053828224,628634167622506078871802304358125698129464899256022065158934147201,421287737797597336404595675570413962217887548806716583961512816770,3451189148037917379826447774256497625444964066456882858131687610429571,76737569289856699081030554731135247577898198427013923669454980,5149771101163569798117804477301765719806980944164209658417519990321285,28272141500726619175538256146241501494030205403029989102933007162153742470,628634167622506078871802304358125698099757965090901998426521514119,3451189148037917379826447774251049784504239597217809153088482094002312,421287737797597336404595675562437539627243200729373992498609696906,3451189148037917379826447818885213271695239280421854223396765092982923,628634167622506078871802304358125698218588119604102358525090377868,3451189148037917379826447774272831179057169087315387155210247001125006,28272141500726619175538260166843005798905431757110410074089646326574526607,170161711160691333218214158130997112977,170161711487512339440479019387867639957,127621141819553428764772843055213850778,2268138293475382792267421986971,766331450902844550339071914514482682226046062134472869,2268163684311957701234832453799,127621141819553428764880929446270742701,1285058432355328686190332349889365841162416,2535602256783869521033714217139,766339490723152509941433781181544120962364842007998650,421296978745723726050233284580280469745641475608301498846111772867,460790293276024790528223875157314373087224116453096371021440397512,51426725805370768604076621217805344865773990596886508681998661,10323464717799236672552021392432915219130821294913808413003,421287737797597336404595681016261385704951413800493718258758627665,5149771101163569798117804477301765719806980940537432145523836646568276,1045472393785781688441904430014220232700245,421287737797597337136550892369598493034760848473652286968856228220,231607702214646525558431828004989977819924587712743618425365755704518910980539,421287737797597336405710870733986735317474545511863244027721462215,736398436002474798862201445935675035797134366182093264,315253630748248222140188188484029975538252577299312873945264493353268924152749818575776906501708475667086543872897535]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 144934877501069322841860259437333391008489834839852066897045722085292967586285140685244969344773500526836132949468615954451352583021119656654042721045259017538791206682899206628153619236211106767501667419851585816383055943072648472755515641097630019595660603447345360249085206153545215401099659502041252532673373470724727465049143674356392533608491709219607572664268591169474026865373364255757660985163742477943877396407172352146102707667772243865662411213644986661730101041394943213848960360646102082242512949571263477970807396335187601944387770383391067107430740519885895985102850971997974562189605230576456937798329369258379123828038322247713406985398677445740554996570098967585956360408662558315798484378659625079214649617213922225410434703135672515669373619203450706046575268533996047952601225339617248989473965852097318113878073831651276331607553883978269608873455383689210245365806981216551263723196175455483212368614092253395467022440033060486370740327649403347526427395391110020351519795030888081878117189685165905123901086073937769060304012932449651696583215201241896622384982072979530521482995366915277161759068886753814123749267400924417819874657040430579864460269196737593156997919252488706343906103278755503565346066895234539617348030220186683515793526841273828839547414812366866193505258325677252384905813703149144417629510184274722515868611872214314524200078683014091715368617859045643956972418518411598124377713576783261822624832859616146731532492322277152938974354608242168366851835852107118051374895912287554502580752865222368110313924864440637493630509578802813592422765464144142155094615793421803095795813216234024816088573433921230477461769493614547151082212148737420572030537511334689830071151752733868381861253554018586219191091484503895075071627649237962709539663961912441568935807716448913147359594593636326171815778225982941415541690295577958909195780188629800721674848196890602260544717072571909844209537664203316977325633269010406667164432245189910410194519069662239723823503217529037020884933645834121144277738929082090052792881241045761507395378426897827475916299970314365486246511746568772311321047882143629684815627106550657092568487443544430011396739878910195948318336704340281315058058628235657307254998515203455662941411069755510573780456441522675793238769871670055843115155475024814590106162216158079797531979369812902048830452149236289691259819086464627382932860731177484619262103072965630652840147150297207336429005861859026883881227595300251674129430734867628703985047285753250587095953815060770303910943631084228898035874637162883214339608243801321223394695461925807790580660613749712431551759013662426871538769085104414961676427384935345828352609133130331960877545509120116154874212670825572523998757324148912067479402984632893948185423302393931700819417793848043120762269912540155805894041166792327354716177901358557645897339246428275238873536326597964841538660591871169084545845536762767716343048466715012007590157761741459647262048052645180417277961864918130563352148615227438392652397343951461041833588344222793494292111168182687955562862980506865740594633684826217113253479818000579988359297250425864386066025575008263513780)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [19797899936848342291484760625656552,11419027014041464830154726854661560288418902950,68302419764418047686179894188078219913636633962568038572766131,93544669299027679888379823164207501379069790827477,766339853600606125956143689753380782648964327391802330,3120133657793421521956983095466820792193517986501703345266242369414964536553681889,231612008904366922870235112453167472982713240961776149454028682902528381072383]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 808502573634316350748870293049934058664474198305735620713716493383856071540193180485569604851195428218139439114762965836405228732143322201397844088122773598348819559042040419008843889870645383077898147757957991733974255439053762814473706564712114858187813705481387718315770682032070243176574157779288152803412000438828833477160217164185030801789996185167937184075533327569304596251429093445839725453763200717610738303237784316746131162322936966932095446520819015434093371313405936012124338772635712980326589257808850744628406204357396933291048882362572255036245680870266877538996794071620179102252739677216290342999895076634553481880228068838818440279782659005595864612364015395978732633173848292189940791842105739578688019213612171805614110333189175780026315746429547388142945526115429124836149864539534069103833653071520527361262735023959890385982014770275033939420012936331113913813088489579974780318619672045956809486609607886045824403221997927088901481037284839140474225729907095742860168246615968678131365604724738547445318783187828266491946612143000006569008542930298069831118966885715068204724235204109973979263020411690324392861261705548124057697464230350098271342031791451334867200709076181079116910505261692751065299379126814309155516394288303277106176081746173104336468919836175929648318865466247758970770016562963674854395758222180410124981384030169904110459396580038376729143672167981579855628100976943579732668993059262433459687486109086223441021717253278926288535328177468429121120376474977881335721160394770841175165519401272837180984053498378910492486653267972422545389188277994354806538462026450756000250113629439042021731347899099881406382806743637224486557996634455172421392383530491130615910348177686840109403778218908219223567074489471921806632346721025459185501673235772910747112512844329234850217194092830456998824666824828604875826575935375249750327415618403533177190784115753187300437860754017176339580897588262593607659728188932159522513847850623021699502766461608987173585924132490468802306321253917188385268117153872341824378647499947546309677789706388031872830548379864435371821562752403802855892961329246722815751640208086878901467925453993944695641338263185038539636140205469204661781960808375425593335124683506407263960234253260369804791030615482400444335057162195345837308211073963675769358173093972506040252746376340522040416278873161640170190954391114171127516619577899759556505219937003598349182883477681914371801608520370823589464768740198350787912746001790938596628671632922936113699110671849535017619834642411642244526926072234989112177162709921386684146891571485553311326681715715062700311735744834897453447955547250123327820664861683627972137052576537879613111147689949812146132098900506959052769541527057330356704502685055082589642480329867934852149427000756322625405480)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93547345410230239984880821503098240062855777793068,736405378715251186172918918020446096955756112003478719,93547345410230239984880821505459423304290600400361,155538256422585332187610363995401237995,6277856088369807281385953781526990868823794194858260739580,703471169355063420968666921670556427345205515313395199]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 334138449176107640088142886637236675979613877036812035463781333772526219512926654492248836060346340018053729731353713598240315978244862515126079199712909312565186157633335043369218206079218857515423030935520839193417858686088036844391290953212126645913506949098537849505694286118121074296687437567040070023983658856851587656979531796769737648575693236900650865418582042004632625147113219504656587501389106357707648683668938069453077771266113869330775437409031229740598633563501341423222976367938266159493677641356408290323067446268378064161779171415166521787231261253021710569104741832831448029740145906133648314505590788016611264059446809901147260168764934732318698222856136755167685732019117584414737452193980439561698693477075808407450055894309117221043474592664530127780844981226027348908153415782480106035134364023008961152730350615596038451220755215525839174495015903000591091945470392504297354246591578587408640573812052575882107935685789097459858231612234469831228065717601114622987480753334113360761686871403029790108558405391174068872028749789449018574624775439724525709284796297474631766230945513201785121110883177034996569030098933335759985605166409297483453130879198278653737148070909767951265586602405602763921612752757248248471251037808336595864062519214173780661171047829088878494039834429766050331040487755647640287290002567638606600296122147446201664117781798108193500054982334775704176746809391537043543500541780975178692053032038585837710183747678002455136175677441643553257312895561000208906118083538196978448683057386005704159652357568652227495010956725183107795723926268747925430824658859387015437870825324637321366658236971889849957762373741846707185249949875559833922481671138882743302391955587308060034099144058749950587973502537210604391149612197227932112643007628325247315792660744786800978237837580781178593014553803673780511673886141920298723732644400826006335966796584062040442638058159164431084535293629820129871955628130190669741653651086028538285902557038687377106187328866436425460937758891517353509508252415131837665857076296517039797635743992220093428675575928580479684492161903909763603257540096152679411928885559152592418202670875980774515769023725430043671270538659251759693680778923510272310192976512758662627179025589483409370679372831322407819151333200853092022222278587855903470242007281380335554466079101103174956687606504218424403550973027431589905228434867691099489880893662152507793426323433346882460258479894360619658913918463185895064211305964467258059067702648443725055292442910501817495422566978812995046838064413555800337397088621394843778891270105814678199570972596660757498927191496096008142862952202072043371604344154691071766063097338755664614382490601699529328192459010545311058790440531078278625009635087729344321)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1393924196049983499771055924317292692682542]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 303 s19 13824 (Replay.Compact.unpack 303 13824 329144565451088307120002834233626534955959094072138193878761131387145086425944326758274794699404676941409834168015313592831811868177697720465275802509921628894842732118828709370323850679430534115696496138733126238088921976982254257203367116822197639238420911297378347545661600665767203012421585981948933990673407720773275160089165218245168723271840913021395366485371166083052663429314009484516543905760650539369721313973869680482228319263113725043398544653124924258913308371519848853232685554538839095825354688464515592297146434950142186792724459661494951695915391979204361542629059244886071618408494411148641988911276825495588098099392349387082397478988256021691804426523940664915502647863246892211659203293760338918350553866033922273714813206353993432335130813675667771561972511493959985598717926789677625719764567926916841178485037656927721014807458768745194552891566394018585154850164831193296604675013984570735147072500733174816853030622279666541156115163999900993902699576805194064184579034133111140545834747658193955223033953676795951540926241639654769355893711915579088740480021405013253133523336627885237797716175224239359879029168307551699072758422022851081748713285594678458243754317456399563521956593184981198110684004043429080450110149088110605037321104779391274605969371331900932971642619470736278917335853747397771021838525404892310861936331112311246944408583437442817699543745959039495516532099019078646383484252567602326522344555718956546970805759451640613558288094866233542526015690418773671424913389805518159327153432528055715959027877395437444286023039497980225119396846307881836073710804072251381830617466588824)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957601699640867087712256 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14126
  rw [show get s20 14126 = 115792089237316195430448824996185360901915427555878881957601699640867087712256 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957601699640867087712256 : Nat).testBit i → i=29 ∨ i=41 ∨ i=44 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957601699640867087712256 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957601699640867087712256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957601699640867087712256 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=44 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
