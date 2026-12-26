import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 37935634227203) (.fork (leaf 90718904295555) (leaf 90719172731011)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 39033266823171) (.fork (leaf 39035280089091) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 110511187370117) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 112711552835717) (leaf 25840603766799)) (.fork (leaf 7600842271574514024582) (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416425328771) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29138736029715))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136283269) (.fork (leaf 6641530511650192507012) (leaf 1237015)))) (.fork (.fork (leaf 47830836387863) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019))))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 7895918115861830975622)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 50029859676187) (leaf 102815008776339)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (.fork (leaf 85837127663781805736280084) (leaf 85837127663780156267462668)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165847) (leaf 52231030448159))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52231030431771)) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (.fork (leaf 1318945) (leaf 18144022470681)))))) (.fork (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 28040029822979) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (leaf 1351717) (leaf 55528894275619)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 99517413499043)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 8412526037914533249156)))) (.fork (.fork (leaf 88859811120685952419553286) (leaf 100617059360931)) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 1400875))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (.fork (leaf 130304007577771) (leaf 130303739125925)))) (.fork (.fork (leaf 130303739125901) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709976289488437388)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (.fork (leaf 1450033) (leaf 62125695688721)))) (.fork (.fork (leaf 91880723694654925561987088) (leaf 91882494649641645491191848)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 31339638579221) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 101716973625493) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 94300641436780481776779288)) (.fork (leaf 106115288719541) (.fork (leaf 136901614297269) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184537) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (leaf 68723570810909) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 1581121) (leaf 7121298999747529801888)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711)))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 15503794375) (leaf 15503909063)))))) (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 57729259987013)) (.fork (leaf 57730333745223) (.fork (leaf 128106595147973) (leaf 128107132035271)))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 74) (.fork (leaf 202) (leaf 7181279307))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 42336231399437) (.fork (leaf 121510062301387) (leaf 130305886871749)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 44535523139655) (leaf 61028197556295)))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133605092909203)) (.fork (leaf 48933972369429) (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 1810525) (.fork (leaf 51133398294557) (leaf 68725718605853)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (leaf 1826911) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 140202833862815) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025113761) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (.fork (leaf 63228697403427) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (leaf 57731139264581)) (.fork (leaf 57731139018789) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 128108474425541)) (.fork (leaf 130307497681093) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642343)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789388489)) (.fork (leaf 136905372803273) (.fork (leaf 9150666052579047833768) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (.fork (leaf 68727060930637) (leaf 68726792429645)))))) (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324327) (leaf 110620845065368920025317422)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735727) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))) (.fork (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))) (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 69827243696235) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857147)))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106302)))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 70927023841401) (leaf 70927023841393)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3326217)) (.fork (leaf 3326221) (.fork (leaf 3457297) (leaf 3490067)))) (.fork (.fork (leaf 3408153) (leaf 3522841)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359011))))) (.fork (.fork (.fork (leaf 3178789) (leaf 3195173)) (.fork (leaf 3309863) (.fork (leaf 3457327) (leaf 3244337)))) (.fork (.fork (leaf 3326257) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3522869)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309881) (leaf 3350935)) (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3162439)))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (leaf 3178833)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (leaf 3359067) (leaf 3318163)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3424613)) (.fork (leaf 3178857) (.fork (leaf 3244399) (leaf 3408241)))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3473791) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11678081070)))) (.fork (.fork (leaf 92368640737296) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 92369446043676) (leaf 92369580261406)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 11274936360) (leaf 13892911144)))) (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 125356003328046) (.fork (leaf 125356405981236) (leaf 131956428636256)))) (.fork (.fork (leaf 139653010145376) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [15, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 6, 30] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 24, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 27, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 41 0 [40, 43, 9] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 23 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 23 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 27 4 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,81367350284300,151736094461965,151742536912910,362875617185807,362876690927632,362878838411281,433247582588946,332092513292308,340888606314517,340889143185430,393665701318679,393666775060504,112160119296026,367281180872731,376077273894940,376077810765853,19596021790,23354118175,27649085472,62015180834,62015639587,230917039886373,512428528144424,459649820430377,512430675628074,28725121067,55033827374,63089512495,63086891056,169343313154099,486040249208884,521223547293749,521227842523190,486039173369911,521223545458744,477245765029949,490439906529342,543218612277311,490439904563264,490441517404225,486042931925058,490440978436163,481642737930308,244119770468421,244119233466438,525629111111751,543221297156168,512434432610377,525628572143692,543220758188109,244120305373262,525630184984655,521231599505488,525629646016593,31947657298,31409672276,33021464662,31946543192,31945494617,33020285018,33019236443,26577834076,22281818205,66311589983,67385331808,65774129249,65773604962,65772556387,67385397348,66311000165,66310475878,66309427303,67384741992,67384217705,67383169130,60941766763,56645750892,302267762492004626020765805,274910391472238,266113224183919,266113223659632,266113222611057,274909316681843,274909315633268,257312835670133,257312834621558,257308539654263,556419732115576,547622564302969,547622563254394,556418657849467,556418657325180,556418656276605,538822176313470,538822175264895,538817880297600,279308438048897,266113761120386,266113760596099,279307900653700,279307900129413,547623101763718,547623101239431,547623100190856,560817241297033,560817239724170,543220758712459,543216463745164,279309511921805,274910928015502,274910927491215,279308974526608,279308974002321,560818852565138,556420268134548,556420267085973,560818313597078,552017925607575,552013630640280,3723878398533908715133967536282,290175846595386507745562780,295012731564574974149791902,3367337155829698736959615799456,23909610725211147210916,38390698153,40538181803,44833149101,37853958321,38390829235,41612054709,45907022007,116561923903672,116561923379385,402469848453306,411265941475515,411266478346429,402469311058110,402469310533823,411265404080320,411265403556033,391706724319651455163306178,191337842970821,200133935993030,186939257491655,472847183614152,481643276636361,472846644646090,226526510551243,222127925072076,508035851194573,516831944216782,2416740668871139603660973150419,111947714772,110876397781,473913975381508598435877078,494455678061052546466844888,113021456601,116241895642,2337464144601039569515252420827,24989077512599129068293972283920604,85080409585223917500413821525277937887,102823137507,102286266597,113023684838,297423793991242605182685416,28042366043830084112618,229723062631056051436032235,478750269027835068952154348,3773396000105323967912179667184,37783490022612003590387,308304126367774272855937269,113022505206,102285086967,27747218134252147839225,2535609513438380717716632735994,37783417958417406103804,1812554594516146522516192956673,470277161668759962972721411,67797605706495997883648211980384342279,233350725533615477018628362,105505788171,461828407236833154376339726,111948763411,309522645683343297752043796,37783526058004213338394,3773395998924588214412358717725,111950074142,4129922732009881355041239863583,2535534551182010452660411994401,305886274800611405979259172,102820712742,284125610047548079492993320,3723878399419406515654096589097,101211345194,2535609513438380752901005349163,34536232493505190301997,301050571504129688235446577,302259497341767518455140658,3763492480381408740881655828787,29856974740725743986936139547644212,28558900509164714133691706571788598,372358007887384040822149432,115170382137,3367340786149004507199608328508,30992789678531565876414272769593661,30992789678531565930457468298039614,479948568225676996370370884,479958604479581744309408070,70457359891139638563532955323616923977,116242682186,3773381483992360453135567294795,504130922225378620865122637,302259497341767518455140686,301058836672297609680687439,24502240263406274219370601326874960,3783299521304960605267365433682,19797899912666431536179420566294868,114097164629,2535607095586705468456820969822,1257898213499594034883698889057,227305210955793596409876835,27585315141253940271372237661835621,15659902110184014211015733945274726,3723878398533908688737902825833,295006385145928715806052715,1911609144309554043844301951340,296214868243694372581609838,2535534551182082505856134975858,459410555597551108461859187,309522055369566930322854260,3763492480676610742045980365173,102283252086,3773352469772257303686535319927,2436495720376259463445486866808,3773381488715303467134850044283,696981374102783336583550534367036677165436,3763492480381408725488492253568,3763492480381408776077034000769,301050571450086497807176066,36749337333016075899269,27747218134218052374919,33650104151658132509065,2476177510334501825987165655434,114094018955,302259497341767517918794124,305886274800611405979783566,305886274800611405442912655,116241764752,30506011840787714231125196656087441,105504739730,34831632655246777520532,696981373615926283982748220930853237166486,2466271563903663596975080739223,691534197289090745499707799550777822417316,489630011036498777707057574,3723878399124258614864468775337,454574999821002989960434091,3783299521304906568672933286316,3793203040733890052314860622253,696981374102783361978372380764608531009967,3793203041619459868643559346608,2436495720376259463439580762545,19959772940113096557003625862894003,2436495720228595412469614743988,302267467254038449236808118,23041728536384761322409794609123772,16772098722737419833344466591986353492928369085,23909772878986988360126,32321614270791040504256,15416493386690639906371913330037189,3773395996563116707419159269830,32026394321216353145288,470287197922664710911758794,459410703171527897864081868,10304702164986902995967419068748238,126291913823769722113052783589614358992,28558900523671824005096054224490961,282920816586794545225929170,2515763782460643896209788113363,2515783127635229215284381618644,2377133843235266624495679705557,278084522940468074709782998,2377115705658155273129506902487,2218658173032152630233998299608,2278072040624234737382498505177,2466254643222374020623417741787,3763492480381408751883483222493,32173968282603196322270,33945143970446965805535,31583672463447323906528,31436639013189729227233,2525627403795174722186083996132,442483380261475680100225509,319167042423477278177628646,355439244482743809678217703,406215605402765844656951784,324003336069786156507730409,1257898213499540007081870234090,1257898213499503969488221245931,3723878398533908715125376586220,3723878398533908730530352501229,30911660032861337989466484223644142,35049271596843900279592537636475375,696981374102595161235098419262847787504112,493256788495342665231176177,4090272371908672979719595069939,4090301392622498481251604566517,4090301396164705704361229619703,4248709354123799555275068379641,113023029754,475123491568991181428036092,109798789629,109798920702,109800100351]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2661458179127954151696540301677616212024143918886082442554500689040158623071760944062069391629317923955261728587226596246870924487841602912900467516842596034666311189598919213343725641037111875465205247588062201202775826631831938475137287425560342964087347652309069700058226441677203033616330306396599762440495461834779570569719205617225453206303327274050551486903119205941839104286396702795249155451196798832411214393223640282413433647698071209942467001945944095752795979461280317468518287553154854894061546519804755965824641172931862355386387872142415141488317189287888983641096045783192115125856906487076388227810539022155727805056985896397697672534220897187441074673735141131923286737367069961430093265973837218351052682097879645300115072539296023648313888505247349280283444244917978488600687422645524943303066759695381187311206948993846597660953771425726021788785869389129627951947870108433953273939697548342794615102318329295512440191523380489029139168857463333247405447147378691646878058486219638881857289255796917707388964633308438514488157533623067792870795664157727889813231049855167475430422153549638366156883293225383682410448856063176240880197034886926214104136097020891818629469905597396328883727695952381040399362156864968843134973551784346032150112673232425151138782088332336858846298062446148281236271942497333683641494942230318796062313680730552072593515819200723069817915726313462570852988846778712742312807352305948030889614258632087676775236279460316341481664387742355876116493516664646560662066013732772514315542356866068263975455669150867906392029292906968693251136646335672387272015382185651939503145206162359167896691743149193539650904764545241471578065030348465348490158384241401852933956541924498115147783807721553833032348013648633997526297399663757630030080801650388615770408705398729432249210865971335922460666573902688200412497180219288307904423703700868537308712148851507238595377588911484107093438025633988849130803258331218076586708294807315178341383492948504059025577574284461189598350102867555008484824611176952943411654235222256672186209028296089495670916864595341403156876810033640199894940975143525833271963891669256884034634622849198560209540731468358352030552859011807357635768817897299931733376328159090378817161919600266888887806580062078442110241194889740755340193541161505163172484151440857958499003108619346486209640964910093427739002721647251039374832576503200210304417916726888472134495521234280213802187031681614028380226036710440102806710326776816809805663962157055897895322466769519640386984284054268598310230807222109506693404563189514793311924053903936016201324519360137733997083754480633661051189553213692646273122421088284652946928707599282002639967135113118694816889203371088047242220771762110512851635100037921963654620977230141888237890711766507406871296011852082626210548476205107132303543379886804292937495484336595724614179319531865383759396587257840803439786613121654481428419767964516662259479949491261968112393046533523651257907531685870666424929018604713164077431446695876444067014713360782283552897708677566823690842217318032470635570017220236228085449609824737848844878428189617020611750208340609523745493646476687985161394520810047012100228007598095878412207878466500957025340958518004222697900793007170120888996310178780886490782202963718404873693207978148728987760195921551321031377477253283876006511033282420222576709709206222192899368748657017666020779968602544566313437830530458320796744807778824635946963572748598127487019672889436996668031300829885058918563343351459352090056621377990132013376949421376793134642747471404843959228362724910252644465899702335034971250443423495104505241086878244332219935996632776395801516411302877605097364151770963785370517874878043313155431547008655418530931564313692819736584705577092438692875915619867260750161270864900259036110883687663963628987177837617464934962592570342430034316428049663396261436385401860791945872893982139707428058238092759972842976027875587007815857815240848302489723785101178625110062699096895943980915334491975979988879405373492136602631225631848204818264915529559254440272744611211284049106248016413067105301829781545274221923970274559610629486856736305207044289129570137166162403427829545401890299121614253010808469791102007394165837135720308875272637022475842469423954444376183099530175053826)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [282920816586794549789331968,282920816586794547641848321,282920816586794543883751938,282920816586794551936815619,282920816586794546568106501,282920816586801150348759558,30255578934535570723335,34682797512225863111176,25680894517037350785547,24795342688717003559441,2317670402008789161868189241880,264782796933714012697235999,2812787166336308824630218068512,308304126439840662986494497,411048357058066173695496741,82961168328381060406225802022406666109332215435674762870919724,2535573237251068093547565322801,3763492480676610673863373525554,309522645467100146088776243,10304702164988673919436088834691637,203121971115918910366683704,2535534551182010452658532946490,2218658173474874488003027538491,32173968282603196486204,37783490024808610927168,2535534551182082530049686671937,3050424501049698372588841570884,22717170333585195676965467746669125,287759176754973586400645702,45677323562231731524274072920384882694458347557455,295012731672674566862410320,29856974723800044570495395249558097,2436538037945628872629344211538,15172906370813698856760166757700193,264782796933714014039413348,28042438110221288936038,229723652998943799147041383,20284756967689808503898857316717160,1361289658887129437629985866436478412001900,2337464144601255746696218022509,85080734133492979066594167933251490422,19230042004891512724051655501550199,2535573237251032055952574288504,259947093583189105867264634,2436561009897618968197820125820,309518217906306064357266046,30992789678531565876414268742537855,34093618750726335107717,3892234614885201898028365320841,2535573237251068093545686471306,4050661917871631396599383659149,3050424501049698372587767829134,84415795567535305761764876140239884945,309521759789204022328332965,222466703393909317098967719,20365421138231644363140675460993705,67798741600669224645452894423341994675,20284568800803837126079475362960055,299849025120701881922097849,28485195987994196284096,36749391391605303513796,1663987281658921707677504770761,2416735833167915194939288621770,3367345621852282959114673984208,297423794045288006176936657,238184952586128548187149010,20203161860192914848035793980363477,302267762492004611255800534,2337458099824475636768634409688,2515783127635283258479910064857,74445774203715786664649797383481397982,284125314881608709078586083,3723878398533872664338930373349,34805427028982903952681496392340199,67797524626382444011397843746247807721,13630789516704225927292148277973739,2436499348039234091454317662956,1165253116251117068620707708585978672943861,4090301392622498481252409873142,10385831803404314033131170755810053,3783299521305122776650427077383,411053226980487224038822666,32616690140372225659691,290177469963011560450560813,309522350157142350796526382,33945143977044304171823,4017553956854797159,1393966067137528633304234686434792353043305,2535592580064181927614629712747,37783417958408547636078,35126834603619243168623,1663987280330666062377869644656,276876482798848542256010097,20041358196073042928672510986949490,1911609144309626105837728666483,272040041290279719398937460,2535609512847994758398760948598,276872497851709278186279800,20771653702080126085675614175761277,454574999820965605759783806,1881896165367509754192568357759,10214792219167991080557374174363195928520954754,3050430545678742395942117086083,162181069680248262223097674804340462468,3367348035571725408464978875269,3783298311641415384663353430918,3723878398533908750318340182919,33831970449157917228006705197618056,10304702164991478743359784409109385,10385831800987052239343518724264842,34156845569442210263649387090318219,10385831803401509677656611004126092,84415795567515960144007297550290391949,85080734143368688774363780433075671950,10883814575123909774813118309637147929543381903,1023691663359497750948041213714282748482448,1911609144309626105837728895897,10884048715314325628355752232313456145353413546,2337514925536680037839022494638,276876482852902735050085296,3783414369405650210799484343217,11419359170842271994150201006718134754286506930,2505877187549818726248376177587,2505820363166608626792581731252,156867889997223168094144632988953220022,309522350085058363916129208,309521760131528175302448058,281711742544706784499864507,1238086333625308026694462641094,3783299521305050719057461842888,1393966072005802158931327558630228347851725,36602663981590121452495,1306833179064121069555352740368888683041746,3367308141019678070733075485653,20771713137712515928344307741037528,305886274800611405979784155,4107678716832420829,291385954105731089848112096,168163001368902042379390615800002122722,309522350085040771729626084,301050276284162521898816486,233350430349677100989060071,2535607095586705494845100037096,748376903511247305821425777809123211939558591579821034,85080734143383198392956350007671034859,10304702135967960400221123665073133,2476109802223759500195002749934,296214868243694370434749424,6032620893468080045755205312399306941917209204108198941684,6204119697107214468588022360411360909124706581849992074239]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 258596010006256380579495123623967530212295437011848288171192140406547387688211390928452393115241474361831170585834464633587892214491366141081901445729823054281834660355049591475234558119951530492401947700928707535777677321777766967746172174943931476369069441583602816495597142087353056902113662980459149931504917395088472950670119421487879304971753080804511295579796531421275729613174357461094368121400855752295507104469006464120644716934474938350015762339012268655316562134583411293934301375934256563897677215262883870870126371239556629749619120154378524921931746886209894092208698656706641398998250789912034175663911096075638808353301222609112229189254428400847305923972777573434227213287781441788276107881705489652896398004857598634362510722136475567307981338551471555866650802047292189299132610156263049239798636886982165253016174986094584495509155730229978942754008356817435433652935068582605078747248006519039358593795655492922555522661075934616328603970161402424130632593890628176618429019488875588807251264086673558920782912543570397360236161770153145879433088605572045663803859750530455610375636171647128881229906615147115251835424200629787082184689521203355287876878363477656518969374459610391325740684898287665124995734318736365914479773835902691572441654995485961611862300871307585073841146758173704591423128516165770509487837242375180896730339626927476577793050451655565622495603780114759423900882261031640883931789655566967136623078883775306051226406302471854941483343565238719690947073203407459511620879335442623554068691306132902107689744109856786954958389763958892382857995990777806719060387915215674697280011212932810884020338209342087919383345101684369051672991854105131427268271226505744123341848324039845211837314657543181853954532335461241019602271534745300067166186235134443305616464819473536417826996846415919624133050644823846915627537862438615904632412659775799728481917271562751997962484988444127381544864049210701096386634447476556752333968128237527778993780157678489456201550555733548441772221262543914668727602330732368700821972446177893841361695276186025134719046661514954399808335010203993664080322246400304707503443229003696824290756347049928555419793881006110161506385801184324855343009200827178512247234603783826149172246030412516095060283927682903515894301143765618716887854677873485298425274943912734635460623831790676352364454670119886180878575454855460749088939311850001331109707858503445982693263930053102911848939867258199426019425252504759058758301999275940293928737514718282656754999700831913087283836627613203350108214120753332012935197890436164954753708247342209275600184702823571702724735734728274966449862266700950585962543390973034425667794785015886201910981126699660339520249086933858643690236893239918381846534978945170817852677308064120732383289228321736431479348982931334323098105121835190844556422098438712929381184933361662809328732965717869804931378637938287028160924396744283724100277871302204771169795891698449708453318150799619807560306343776792098052764724931652041789173942706767403336005064117564805177684038599567410265539872786030910826921745399916402827448145385426600870048507387495311320755496777126160888491804918588878000970000960230284324748774618796090352608980633682475493248725293014212813182784581546629313442186701646874036021788580632914663018143376479100714150259867032506461332512713910312763534134224678622658036962621215954464157841483787511281527929555972803830694017649359389829039784037556219765579175308008671044045603260731519551157570500057752719090489163283500412623652321007198589423697323645513231488193989692950049037723419602856454792062070976224965822291328259100377587904456107600017770314)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [151133585647605209121985539,165507790830266260795410344107178202120,170161711140884292589503940950469383183,2347411190672011276258861388816,28558900518836120726630940724335635,10973219025011673613057445697631738572217095191,2476109802223759511190119027736,285341177433676756256199708,33183686005751530602567561067566113,295010370147117773816501283,10527193208743018388245039242128516786049782828,2535573237251032053753551033508,20365847024664450276893813787333813,914746799889189085788320324952079732970679,82962296248093389269110221913610940604064520713942219389801657,3921997159638240410497545671867,3931900670211633643501377426621,914749459643373729428114477731924622382274,914746799808108972233562450759506815227075,28558900526089675608294316799988933,165508845783010271029999256279255356615,295005647258153567938286792,218841106670827722264286410,3367337155829698736953710187724,93547390251282746671895715477217960625921166939343,3723877189608089100496201880784,2416724952245188803124070225105,111663265045577650314176588846922339539,4040782583748739252703300097237,29856974723800339790458168908747991,18243686595565582448212272960703207926042662104,1851221156783989188807646457891859437589723,156867484299476013837019420812998087900,7493731031867593726221853705652942959599097053,229723505226832825865704676,10225313145530185322490860937498523927315396635496590546171,7552640922260075153513903722148384711084315606408388351241,4119731183410049236707577899337038049552083085648248116505,17530454754501486572843686926658992231437735198,261206932189061450054485971530370946335,299840169602647393511413025,2535573237251068093547833955623,16633289387132188019926716007060777,128285918086631072227387649062010131759,2535573237251068084749593449837,51427902905619803127737613821856391001565819075476483485210023,421298987639090107604524306386411244503979424480354237989877192160,165504545377326163200255521774007227881,276869546012329922650183147,63217439763390750121356922737535940146752600151533,1339479682118900423264217578598074873255408,1014566271573906905589025368717475096347778208912815165688169399770688606594535822514161882623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4325051808758556151734280728506612796961819582074302530685388026907098514400883302714458272007433866624361629297750719717377586977301717544890159649428715183834002195123681528957365257711550061629204982305984565830598573847067237911620065636950737528703268731812699809058113771116773312831110133720916766284675371662088407656512160481481545512857406732597167937913554465284318510228330941754025123769773796808337434808521607137796529258580266686323869701839396110399211488384747696740196251143925571648757931990603620643427424812538780631015429664757725694914846981031528449281608061749813429000485721136269709720247200712113427744629776175028775340435853019908084625194280762163120201019509782949044712342947589377994128213082122603379624057609700385624893419475090899941714250929252653791079365965002907399308893592128372439452793963940013419654487841980237692394314474487660440633820530743035772229596047432009151488256055735569286746551908523961296217765613968882206330694873421876124604759521290811629595512381947594509033414958835954955550815812093842742514073743554494317333265796589800871531153692698425365346903792732729624699362377293201142251571165910271570191947590602770313386632063515046449750335719656813244637019367138808607089392478826667435360857193910872162262375426999821574895206752842832161075659107713241423573743827043209789158745241729942526896526523935790449305842036749067757256009805338853160256641867777478948828885664026237914453352664843135467980846140958223465899649662782979577434355934450713660049307936824076018378952227307965564254857194411911979494134776059661158255082035060546589858753943761339640353692044859308758884979304473652015253475794142130176843642939567410595843174588455846608944970426833980922864897369184293329796031387873852875778504891499786249445561111652275953406547203439456962735047973515626380379720328373890505075848407930794919137746037382099192085895526120921565222739960892129694242330315835514790097086268908373527667730596464513758383176508841953073865516518449750350227030278092228100633772791850006352960546002128612883039721698769710704604423049154807129010153305369179251407626975728148505198014241812934220834571335883715744241090128310960886219384370278610711675948250720704887807788585814116910315464689556377884931206829054413741846523234387749734929502850450616187562996793768373844369484556325616582777646485871650087037269890829470615434066558654385870014203737416390762014654217361187939244545023019536785581698520717898279118989594659480251348778332886890401702944532903706617362202761441187282303605306499912666294367775291742698911564507528430182248288268005439774379386717356445603783007453565643023376247536032488897149502299997128183671947775379123463955371988595519043798277997913503851872368280978913274666907101298022070909210275938538137616741351935760858948203993767851313319819205117992176251248307737441042451343378637779115836646278747319853823699797186560320910542172222474085070110016534208045157947859910492812381003512793981066156475304349)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080734143368687593267697174912046639,85080734143368687593267697176254223920,1257898209957026416042617640499,162183666145628870042725544627421124165,2535602251470738844647759025781,454574852247034997724976806,1267801733813660833923711407783,736403917659438176521336197250978241394789821671806634,27585344862694772468870785960679085,309522350427358332196886364,2416730996874286876269943756643,3783299521305122776650426029925,2139403409131369572242070607718,297423793991242609478178663,1361291648915733000280632564531543892301675,11151712103540825691087999020226725076443993966,2535609512109206254528251795311,279289906697023172663285617,309522645178869769937065842,85080734143383199721572292067951679350,10437995693737497855987702391867235491653097337,93547390213171121576750607569319914495152236009338,308304126439840664328673147,11419032459888644730209973629611225327045187452,93547390251282746671895715477217870527510275692419,169491985955963464287423682298336515985,218840368746951182229182354,19067346923597937600145199618856851,286541542919107079971280788,218840368747017152926848917,276868808088453382615078806,291386101679556090804836247,291379607488893422549604248,233348806928120990322136985,286540657421288972756457370,291386101247210526577268635,291386101787642481861728156,286550103253192394753185693,93547390082502692679110237599384065241353242810270,226094956790470441883146143,226094366440605892532770720,93547390278505336025570792554287839122051732608929,276868808088519353312745378,479968343531693559997667241,1361286996617747753074191885411677296138154,2357321966164777686268879574956,19067327115347054868698093550049198,170160737614936296251548018486195525551,19878643307744004363059894141851568,170156843362579415745880324812729227185,166168915966501174605164164647635654578,170161711140884292589503929922067109811,4050742920623966138008735487924,2327604149305485279923935647670,19148862829525142455316354115573687,13630769658883990516867259380668344,2227012523872751763697787226648340811290553,18580598803670650117329899989768122,170160737614933877809324730900802705340,766335836076784344850925119870300187384018628058027968,13630789516704225927292148277974977,1236234549404582221345755784416357625922615209720158147,473923715550627485418002373,479968344648700631291533254,470296938091783597893883847,489639751205617664689182664,478759418901152393321519049,111665294049197341892448867941690382282,13630829150130953333196330930280395,13630789515496923997629956281735117,111663427859507233471161426821830023119,7493731025885743187018365816268010958565414869,4040839405623516472290869254102,111664239264854285348659116995899561943,111664320344970261942849468713617594328,2535534551181992438260023465945,696982703574217583366856853408537700702171,3367323858974046723131675645918,37783454024602115381215,270824178864266266725849057,278084522940468078199445474,278084522940468074441349091,278084522940468082494412772,170161711725194409131632807323228182501,276876482852898336198137830,162181475387869920951323484027938772967,7493747368080310880662679352639337445022537716,309521759789248006552524790,170161386622325797869040726342818666491,309521759915375184396982269,13630789516704225927270155629500415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22906234505567713343211514156569925287009690309327291517425328069537333814790754759326710051162278840686391668277156805829537594612777725534369915726589527580843414381061365986615199939519478628408270947917670219909241752168496978224111060796365487400815814669175909966170414617217792029294698117237022163676520195565673580327195628110823085279164804328987344808681568862618199444389115429864533885602031664421609224271656887399733015407926901047045747926893351114436136875347402197123369440836148589199806211953532772765255704361180722076553191076419198863341107869995191859718519656803599902499779140819499780580079435189397159273736735301823606003776418695207149364479832150319113338663197684888405830226761914063243689665691932437588455732156811447904020778397017569541899807938623344373473030456832594633290044124421592761552079278987739236916844461191470989825663765358624819781964541131420138473881874673572448109717198036398445816085414467518825942310228263975167516749725732212530841741043063896040680162604328221896847891293667209610518160347589296695002034122247794665005860757405990250972568602576317233984726489654920013613323547536823447148151858804375701994117623527040108821422190405847109576210473702725213160654919904182212382848128644818849333948541053460298999168024875983615724940726596036313401232649593542026924609283757984927515813361477770084993017241525166506612408070004990620501825591437815565360722946137949312598554188154857084681891882824607246086797230580139603974668550593918362909862723963913519879206486158028087200099668583215282331274944765200697226696368619928591443210217788074475269856124138741359206680373455302700426527943671954297667562271284353156110850551049529657177974679843714513511739464437722653951721117419739141764045127705928356611453032692518723719156660160373599209634176495285680805744422005892000550269575359385114868729296840341702882690125454761191610054843720874019579888134019314960591189160270653815371518196104044576630585295003407618908954633401847145038905940455373208077351412262337941380614338019534846502297960564032833921455841402000409006759824260043953983304453049544446645761505171953415681921166078852766528975320646316418417961622924576042564241178732277268795223848870587911635105233119534490596396567127307957862039950817466180704760628158216278431499623789638031048420561594181889959285269450218546382674226566863422323433123870298052762825483831204196189800854111669159144497934681742856551957033639522091179100828829700197350914702645955578378229248553323508804760347875621521084652037799025530635392762342855256102605048753489382494758396605782752377063085745547763862816279516664706864667023717974219582489449801118158822579674749437171133640706230620659273287230022206513737719145566743142713898718892454683232671763834916841022004649398633783864307363610859851020383585089613526985860331699992730911432878507345089482773789929341815900270367427984574499462283583742458039515373383379121513237819869615600461340881780734186997178259143203656510674448381956584419700264816645210651249072211556249936768242011983846538671010039951447842159346360970005404917762011630100416158363836943403210238405578314740789819520933632980369875854242389322523552155472450051953639628041899880937754787574707887740646635196566230248074672368515571167915689918110078555431412300080573154664863203067005)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [33945864616756353701895,20040902584573217888609679325796365,218840368746979769531504685,20771693301656044341999321574807611,31731534688199157979201,696981374102783342633197795423546388781123,297423793991242603572074578,19148892559436278196847410905618517,6277841128439939657406503498621967245803382817574188488790,278086146560290300984825943,257525994920620128942168153,142243623358560248810873894585479993437,30586745259802043801457001245644895,2317695794469416295806075672672,10214901094901950101826106956627067516956711015,10883961594388574323194604679529636671127263336,1393962079453541278556025408864099797047406,2317695794469326124853992101999,10214977356039682403244365502295870803732076669,20771544757314843635122287049709695,20771544757311301860260134815799424,286549216710475402313996418,233348806801897055453452419,281713809678923537602320516,93547390017166484226027190053162034453185140365445,299847253152285948957169802,1219707598580693860304878230722588162922635,170156843342767537052582201339877267597,766331084635394520636375967893763161889136369657452686,281713514260802380607264915,15416493386689311470529819289327772,11419032459888644730209973629557116160819075248,1393952113407975449334380693694638156159155,20041358196077470417474969109010616,93544713911407777629880111228658241357940639668412,6277742341158206361404721192864845031029655869876092541117,51427265258768026512627476677780000570223385731338997884786878,766329623133757189733457764200466193458928293214689471,766318296362252514343977910801669193097490333420492993,11419130463204322223350012335550186992344242370,766327430881301193379080458673217119538925112883681476,301051014280030657893308614,128285918086631072227513749849156884681,1393962079453541278556025535088034665732298,2228535091959916952034807552203,421296175227745557828904704676716121239526938191694904446260877518,6277847101595570240525898114271859862693392932889926310095,1328614575321238522494210125842530453166289,85080734143377150074437397927974017234,2367224277700580879270231152852,1328590646377430392433241981163443800250581,1050918240965681743687792638795109807429846,111665537477736337194654561732506982616,766318296362252514343977811749535036584850591627614427,766318296362252514343977811749530609023983933539129565,766318296362252514343977811749522787532423692414654687,766318296362252514343977811749530313876078754186107107,766318296362252514343977811749529723580268394406844644,766318296362252514343977811749522787532414895784564966,766318296362252514343977811749529133284458034627320039,628634167647031994201916995793095610062219409742361349202847733992,5149771101364486096502104029537039237629701415493299513020443161532650,5783329848042526131676778884082000554727448276979169602563218696935659,231605493628855605910869170177426728162954525449429537425300691838521404823789,628634167647031994201916995793095610062219411070400854705717909742,3451190793944233744008379730245868616559690717504553036382120910428399,4745371901357226499582098803231744777525144252778868881276832446322929,82964454214354172547451298883346371546232565405302947788527858,28272896445054687061569250245566265865616343034162062248525943803215091957,231605493628855605910869170177426728162944554291814959920132061875590541121783,2268163684311525355670604093689,18012919148376628750824594969204986,145565882031834978575155155213290313979,1393946130340214332373555226378803631888636,421294367103668731377974175825685727100135069266685415592358582526,20771673518789209837744637963671810,28272154983991162830916646750174161152704409844863582500338557946382162385,766318296362252514343977940509806232964582407920687575,166168915966501174605037795577232103896,1897312203807585123622041477183870033503810192276421343537320954785479122253421046,5709682307679990294354630212673997487156632063]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 574043563134119483485946725781468891004584966384147155126048328134098173862095757094185733418849889106037181634518407798961516218164695948224136290782572619927217407205968404442484662954874756187647975342437692741529881823948682280093890071030270219852782372500492063716676213635549269521618088353501203343678656959304408630660470164774977888264116549451203908085596524413193336935779142777248722104758504865036124349800872721621399781688626455058761714368586024357526003601280615349015863004368035191603011729579026814641485780790239942105453197303368258932164291976970854554839873220954093353637689567069431400275241613889275404057742837922410102570169224470411442651298822178319998460485449020120980186174517933930539033937479607647855891223897719569701193396086689063327463797014678375451932572598702819506090244199009830318632511292680579315819364766513324462228902483280497577241752528720328787380137729801108455284040599417184887321503127255065875887991396618892098940701597455070964703307186675704974047564734876486103454243298986100866847795106264211356195598505517622093796338201492218807809856913127127060497185854983641891115784035990273574011371662074780910950642044401728825555443822254766651940901033267758153385767129740558184778390871617060462066341974728264358716882778832800695846391542059625803523723436009531537138269610353256544645112108383638853295837357127827520513874431766065041839299425358674973646027216397813131010091344310842683365634115268701972667890402905690851189054573532092700211672043994535701819572603225847047206180485469592003725961777407582852965675408232864849090287314775336251767575855831885976950995553080972595653433683464403739762905374058050814188147229423475890208825839706753348358385508048442653959662918043199107839110040253085384730315870875151842357124865519388084539288856634897608972063534822066679187554217433314867762733540088896012794266307707695075955696150315303085009589584490890679921948782404272675316223215356779853100507535244685658916083979517826483509493686840166671636739850274754800590063611581109047785071894877077113001378383690247180582940743952462519205555561075614104225520254524787119908973108681509709620244661192562682817156824468689991240575544888235180997852529689880166885463820700864627004340373125056154767176669697370590386796800064777602033946746338523166484642078252800858197730567508314345895957612831958397161333915439783527317576158694329766948831643752601568688912412374180661010716008427528332326711782967106424070978488128135429607160834998726571060316015083569518988494259028995274520867330099900244390027041242305474032443328926868849404730679472171392332179424590113054098052720015477135492053937903535696737363334561934757923827514822023407185188880056607349341668919185872512180244336413812537201982669841468730599474146570440055303861355688832777116620898914424242618915930011806483999883856733851374097184440921310163095822860964496452217079401267277917324174327531419124249842410507169193717917046310749536131112899808938108621533760651816635344662602682034664947377781226512386203136469638530572006360844160752857996331958630359778157799365337712358741759441616598636490387505013304047343528572264600863704040711629370338203395959355904753833084882082201347012892923061649743665409527497375190487066827762622774962525299726463272142)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [421287938713895720704147916289778883857384119018206529658570054301,11419032459888644730209973629683282921083116198,10214901111519409994197340115503407219449535247,11419032459888644730209973629557111762772564752,11419032459888644730209973629556953433098165016,93544713911407777629880103973331661402249190349810,6277775273174734154001068940369082565201831191744000990199,173312185815088768891327729790883039815192893551939156782395175129677172709867015660403277066289982197801981540478179740528942079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 17071784603485789409395094479851202298415373503318216733621082728048235524955095884301184351881447375814554252788830014937999972662002028002757657078429390759281486992978859343246395982836754430165832380339300223426102880471060740588010264140046207571340300901088718828392953766306904039069613621491040506445245028245743725561098555031297489946435679059905461758295690682038138227279216702373139434514499811862835958980670895033898268626942668896865959560476212670972302729643429280066389821307882509767968588069484079227852636283565914863628020308019064489127762472274247006352684819410263340819001395380568032027981705918934540961186411997159389195466381995550338368930457527515682373745528691317380137972816659541124579475324927323208142586889661465127689278122237728766990020027978978322950575255178009187161589654558657433920310153338520954271174312924164800733899418495527554738351398837858872640083106839147668518063767746674557022004456959556348279729232196963852951233037586916048058022429290342624228122800934861702198431208075337801370727473795836980296654651006441480388621837794473886634212995159092120796405868466216729244721838475576628683871957907121611844641905789658263452624947538766832591805935537516333309486997188486058631338961682600971273363163224443768016791340962955959991941625101362693611939570526703687079960827898003133805978718444017303378857671418890468437271099561335568588593831301542384624699552883561086718463616165617586074800255584791431069566263873937912234317249910423104808036693128131415784074221868724637763852385139537413979280004803696691198714851031435241054985956423499381860086500362699872504597122856765914135278909437893389610939124789805134051791714449461496286923175008240232270976034309651731696648139499469103481345621706360035150612724595435046675769574019018064877079261696127446859651173389628791737194299954975366011479313665006019181777790708206493248082993184112938978020401877640844407761013779062943376857239074955172249089759656553585849808163630507300036337885429251740158105501190512727472635007762585487491238548495465892471398505923884527810725899546695255354178136969071927012054402809922960093084889789398143211024729037623677380488502677344374699715893928006755946203740242285107212451639590238148137906411170699074907453254573073292600041120982376037072617866858789370758443742195348379555888899692749206864151607879748594246682195210512680346134354577136239724077278393064632700835234959012645779827984792853450666490085659171391101092218080641250698854679881100546864234873946502541514312847914131654859026025772334066322637826999931928830577218236958474240209070124231202803067008494263921263588544116024038979191377800645659886160586722099841318315488956838310706578364810087821549489113174862720939557854852948154247962946293289093838442031662217272021331215776)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1393924860826250577418209671576774394518582]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 55 s6 7168 (Replay.Compact.unpack 55 7168 4713751845044198556358852350363786007184792031499939840357080480690944848986090979096100337272907507112958613293884832319146114517701089214736514613158168607819259281948751161829546475788262695044969358035107340648342723521299467496997721390373871490304476333285712284342012632119890698760)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195438295202539563131013421311395031782153079650233192103804928 := by
  have h := step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))) 7222
  rw [show get s7 7222 = 115792089237316195438295202539563131013421311395031782153079650233192103804928 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 95 = false := by
    have eq : assign z 95 = true ↔ Seen z 30 1 := cell (x:=30) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195438295202539563131013421311395031782153079650233192103804928 : Nat).testBit i → i=40 ∨ i=44 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=190 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195438295202539563131013421311395031782153079650233192103804928 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195438295202539563131013421311395031782153079650233192103804928 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195438295202539563131013421311395031782153079650233192103804928 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=190 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
