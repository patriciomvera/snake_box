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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 37933755179011) (leaf 37934023614467))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 110511187370117) (leaf 7379454317793297612932))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 7527046280383705464964) (leaf 25840603766799)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 114910844559501)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 12645793161219)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 7822230218758660702340)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 47830836387863))) (.fork (.fork (leaf 47832447000599) (leaf 47830836371475)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 100615582834835) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 119309428007063) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))) (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 1286173)) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230797)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))))) (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 34636831121431))) (.fork (.fork (leaf 52229017165847) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (leaf 122606218076311))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177))) (.fork (.fork (leaf 53328528744465) (leaf 87046201075363972919820304)) (.fork (leaf 88521357631641) (leaf 106113677910173)))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 55528088969251) (leaf 55528894275619))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 99517413499043)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 1368103)))) (.fork (.fork (.fork (leaf 25841275035683) (leaf 30239321546787)) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (.fork (leaf 26940786647049) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 90068884532266470469812234) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 97318390292645) (leaf 97318390292621)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 97318524510375) (.fork (leaf 97318524510351) (leaf 131403519221931)))))) (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132504104607889)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 33538661834773)))))) (.fork (.fork (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 95507501207548606221221916)) (.fork (leaf 95509714830349899919622172) (leaf 69823216607263))) (.fork (.fork (leaf 1581121) (leaf 106115288670369)) (.fork (leaf 7121298999747529801888) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602263833815416992)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))))) (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5302198343))) (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 99135754527527676485861384)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))))) (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 114912724082885)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906933904)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995625029)) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421))) (.fork (.fork (leaf 121510599237781) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 48934106488855) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 1777753)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865689) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862815)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 123710025113761) (leaf 123709890961569)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059)))))) (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 1876069) (leaf 59930162520133)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 128108474179749))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (leaf 61029808136231))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 1908841) (leaf 57731273498665))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642281) (leaf 66527500509225))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (.fork (leaf 9150666052579047833768) (leaf 1925227)) (.fork (leaf 59930564976683) (.fork (leaf 61030076801099) (leaf 131407546245323)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))))) (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574827)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))))) (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946257) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 68726792364093))))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204310388959)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))))) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3375377)))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3522833))) (.fork (.fork (leaf 3358995) (leaf 3277079)) (.fork (leaf 3375385) (.fork (leaf 3408153) (leaf 3424537)))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3440927) (leaf 3473695)) (.fork (leaf 3490079) (leaf 3522847)))) (.fork (.fork (.fork (leaf 3244321) (leaf 3162407)) (.fork (leaf 3211559) (leaf 3309863))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3506479))) (.fork (.fork (leaf 3522863) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3178813))) (.fork (.fork (leaf 3195197) (leaf 3309885)) (.fork (leaf 3326269) (.fork (leaf 3350935) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3342661))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3490121) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3342673) (.fork (leaf 3391829) (leaf 3424597)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359067) (leaf 3277149))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3309933)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3506557) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695)))))) (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 1695755) (leaf 1695883)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 94567664025616)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))))) (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201194520)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (.fork (leaf 10603847710) (leaf 13892829214)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996)))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236)))))) (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 0 [24, 29, 17] (by decide)),(m.upC 25 0 [24, 29, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩,⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [60, 53, 29] (by decide)),⟨(m.upC 61 0 [60, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 15 2 (by decide)),(m.bitC 18 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 29 0 (by decide))⟩⟩,⟨⟨(m.bitC 29 1 (by decide)),(m.bitC 29 4 (by decide))⟩,⟨(m.bitC 29 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,151735020720143,151736094461968,151738241945617,151742536912914,362875617185812,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379802542110,332092513292319,340888606314528,340889143185441,464034445496354,464035519238179,94568470122532,367281180872741,376077273894950,499222576205863,376077810765864,393671070552105,21208797226,23356280875,27651248172,19596021805,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,62015377461,62015639606,57718050871,62013018168,178140481753146,160547220000827,178140479787068,230921334984765,459649822396478,512426380529727,477244156055616,512428528144449,512430675628098,477242006474819,398961164933269543421546565,58794086471,63089053768,55033827401,63089512523,63086891084,34536232497912903700558,178141555494991,204530908565584,239715280654417,178141553659986,204529834561619,239714206650452,239718501879893,459650896138326,521224621297751,459650894303320,486039175204953,521223547293786,450852653797467,521227842523228,486039173369949,521223545458782,21745864800,25503961186,29798928484,21206896742,56109797480,59867893866,64162861164,32174977212080062009455,195736424386672,490440443531377,477245765030002,490439906529395,543218612277364,490439904563317,208932176760950,204533591281783,490441517404280,486042931925113,552014705430650,490440978436219,244119770468476,230925091967101,244119233466494,244119231500415,525629111111809,543221297156226,512434432610435,525628572143748,543220758188165,239722258862214,244120307208327,525630184984712,552018464051337,521231599505546,525629646016651,552017925083276,31947657357,33021399182,31410196623,31409672336,33021464722,31947067539,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,3664450022650534889795930886300,66311590045,67385331870,65774129311,65773605024,65772556449,67385397410,66311000227,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,274910391472301,266113224183982,266113223659695,266113222611120,274909317206193,274909316681906,274909315633331,257312835670196,257312834621621,257308539654326,556419732115639,547622564827320,547622564303033,547622563254458,556418657849531,556418657325244,556418656276669,538822176313534,538822175264959,538817880297664,279308438048961,266113761120450,266113760596163,279307900653764,279307900129477,560817778692294,547623101763783,547623101239496,547623100190921,560817241297098,560817240772811,560817239724236,543220758712525,543216463745230,279309511921871,274910928015568,274910927491281,274910926442706,279308974526675,279308974002388,560818852565205,556420268658902,556420268134615,556420267086040,560818315170009,560818313597146,552017925607643,552013630640348,4107749085576597726,30507002302834934255472677865918687,2317670402008590994683928187106,3723878398533908715133967536356,35421856170492501987558,295012731564574974149791976,2476109802223759500195002749161,2476109802223759500190707257578,2476109802223759511185823535340,295005647204103767823323375,3367337155829698736959615799536,251482546378130106297258226,30506011840789485172599468301488371,311907879299243541086212341,23909610725211147210998,2416152824,4026765562,6174249211,10469216508,36780085502,38390698240,40538181890,44833149188,4026896648,7248122122,11543089420,37853958414,38390829328,41612054802,45907022100,120960507810069,129756600832278,116561923903767,116561923379480,402469848453401,411265941475610,398071264547099,398071264022812,411266478346525,402469311058206,402469310533919,411265404080416,411265403556129,391704363136410020340699426,391706724319651455163306275,31289353326164871090468,33650536567599693697317,394124871286943072905269542,33945864629959086248231,191337842970920,200133935993129,186939257491754,472847183614251,481643276636460,468448598135085,481642737668398,226526510551343,235322603573552,222127925072177,508035851194674,516831944216883,503637265715508,2476109802223759500190707257653,101210296631,37635807919851809476921,257527913381994995692802363,104431063356,116241502525,111947714878,110876397887,3733767402735228284338795843904,2535592586410618575069825765697,473913975381508598435877186,494455678061052546466844996,2367220645020199975997378335045,2476152119350389026210031046983,113021456712,102822875465,2337464144601039569515252420938,301056917940763964056211788,3793203039553154290014651683149,291385511383846930658562385,217632033331310301114667348,85080409585223917500413821525277938005,102823137623,102286266713,113023684954,309521760167592166357209435,28042366043830084112733,478750269027835068952154470,267197991683150166724317546,112486027627,101211738476,309522350427382525748711789,301051014280030657893831025,308304126367774272855937394,113022505331,27747218134252147839349,2535609513438380717716632736118,37783417958417406103928,8600633083084024076584563507335553,24501764877506079494713451443851652,470287788290532664729211270,20771653705709708188292620749050250,32616671994013257273739,470277161668759962972721548,67797605706495997883648211980384342416,309522645683378482124132753,309522645683343297752043922,302266286590364541470970260,309521760131563359674536341,24015571433298488652639064568369558,233350725533615477018628504,105505788313,3723877189608053071708579172763,461828407236833154376339868,2535609512110016909059322253727,111948763552,28883300220580992939598538756723105,301056475002715806500065699,309522645683343297752043940,10304702166201142054406405964435880,37783526058004213338538,102286004652,2535534550886862543083012657581,111950074286,4129922732009881355041239863727,102284038576,3525797111177821447951515521459,308304126421817466236506548,114095002038,305886274800611405979259319,2228539926482603772240298643896,99062419898,284125610047548079492993468,3723878399419406515654096589245,1881880445346907620353327534526,32616672055589132177857,308304126367774272855413186,2466266734841771506305476989380,165507466301828424719526007485348647365,2535609513438380752901005349318,3050428136091370625695795515847,2436495720376259463441191571912,114094805449,3733752895034952956849879781835,3763492480381408740881655828942,302266581756288516842918351,3733781915305984538622387294672,2476152119350389026202514788817,101212262866,85080896432399607344424866670119424468,3793203039553154298817187156437,2357267558304590876233798455766,308312391481982579375968727,4120019211105230444888229417432,301058836456188620449812954,37635087308723570053597,24989077542822864908519858592584158,70456386216624323759461067773664432610,30506011840789780536712606355067363,309521760131547963826409956,372358007887384040822149606,115170382311,461828554846790351815905769,3367340786149004507199608328682,30992789678531565930422283925426667,3783298311641415349487571767788,30992789678531565876414272769593837,30992789678531565930457468298039790,30506011840789780536677421177147888,479948568225676996370371058,250275687080299874030621172,250273620792726850219020790,250275687080264684822008314,479958604479581744309408252,70457359891139638563532955323616924159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2965505292134351836294963436108956157014236542066394294511833897862118603492971632424290538939950545542226502091772569306038977616251314382890541897068544612258559336218071284846169354440402943696582719746829070203819004476632753551490287672007700696213637326935219098001250246603825499713731341292565121192150046298799637119529752912250621119009232102296566007786308573786685973433748768486770298149171533874196739440719501328764545814176513269968062817053401472512421034955613794663319812224654418657597435314491646297429156466586210114560593524099876441004365629980113423751076025654559993444586045211406777885500443736634263780355504998687228491648072861195626500030495397014107867620673392457562465024276035607243984936635794392451707469862807048436515889598513297562910495608627798604815148987192813559417967896609101402915695823579979232407795284262860004514082267516577422252740366756370044202998240212514805306517693123038261620330296015952986659976865353757245366254982587351577475356107342916919527428477239499937599565431423940907382660105646962344302675953304756601903085910441870363296562704221465794568898288775168145918579189623258746126569075915080120057683911084315469517346308438776120620057582553539469985375134670145230383936997111951804899457142586615928568840722844146570206094643068051893621801432088731667918585870195381506384611866698317867144967492622622390166650157416470056025289355905377876069718592805749212952877895916368902001802941472758978763069798788467012298299168999757769772285081811638829767062154086327466097775319818112844702269729023549490373353558123546495901401478115948443556633445668000067396005644342996238154041932022307945090152117587740338104634514472238089308969605234498993150882254200261350483552286653958861488033670993628516569341080429634789232996381124718788813558964949961376325377698696968258909231184650557423063902293081080050143622242109313966940277061072418977243837279758993615693560954370557563319062241503000751812759176680871977431127173747938032647390185681046871007911646334380283299936076919084841891736733726257915972509790069675177582430710147032187566734605968507344525953770420148888483816835417035592841087241349495838955036067534722142415736972352834755711453274564377992663508263998703135816130334920648215052987744566885173680207675025248352080769979855258428998125354292798474442704106643290039931127122462625172326556929920236787680940300022848419074503758765598962258175128077678574950338294496901341635945794499510175999354218622992940769222039507268531823552081075013324128021264481648762217918575931892426175896157633420095591347644618105178784980427893727770055357174831724811281955950747488921639165372632010033053011402749297549314410132455712538955026738524038793589401469591962194593580562610158621962935505320041822996765331710709371665511610044447843455497569787483597879701773639967417440594080980874417964879940361743146404185897450487165263377871475648489792980802126363258919180101436296815237051430360428032558110458710520945702182608878028734222835362893567705812118774381794074886344218458128074175611241203268038901449584453331985137941057808776532210655467820341080914380065974587910716183575096995268347942442846061345665862310870482402340076995078851185289410603012549861470925154181700907590106449236209083385401143840209551158932598544394192127519995417962366183978963498311516849755600887005623439037455907029424269115373798189144678469545542166068733921170166696160268524204954195877424706624019799255221466448968175506294487427231092940497492240257293501061092119657788849394618906136995356538337675106313610592543756556264814388586664977818960790398296839347751972045458768283960018479647944104797534764166078729566264691761373452412119841474630158504169830065859699007044652936630695852226263337386690427867756062935343512238557157097327719068534887808101043147707231085866641242725660305606752508502167346448033073558729336786039096956589734372467309386376410492538980237056674134223611607258632893294502639386069393850439851157879527403321449517054693567188859889083018430222773247555615871907553608554487909134296710681106431887918474159470349614446222922143433568499502657567395589895414618648787478601021884475253945188314462729583383647613592308290280182057492512090720469041509837583716169647911488792974544231568224777312525393349920217579081670203680536435841642377896533236827748110255801889758295760044034)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [110873776640,115168023041,116242682371,3773381483992360453135567294980,1911609144309554032844085170705,2832560357779561272978568679958,28558900509164714169720504127623707,1911609144309572047243131654684,30506011848043778176258150432543261,302259497341767518455140895,2535607095586705433272448356896,24502240263406274219370601326875169,2535602251470738844647759024675,22717170333583424789525594194350628,3783299521304960605267365433894,19797899912666431536179420566295080,114097164841,4209150892753042071183292895786,31073919316944844212372974356173356,29856974740725743986936139279012398,3733780710070000138491606798895,2416716485631858346873209000504,227305210955793596409877056,3723877189608053071699988222556,101209379421,3733781919733707576651456385643,3723878398533908723922275439227,3723878398533908688737902826109,295006385145928715806052991,1911609144309554043844301951619,3733780710070000138483015848580,29856974740725743914825768682164870,22717170333583424735482398665904826,3763492480676610742045980365499,13470989573612521290281505942024016437256327875,2436495720376259463445486867148,4248750463800889492696113746638,1911609144309572047242594390763,28883270503974387380156560709915374,2337507665930509660763399033583,162184964378319173067663356096038966001,113021063922,301050571450086497807176435,36749337333016075899638,27747218134218052375288,114094019322,113020539643,110873252604,295005647186089369313841917,302259497341767517918794494,28558900526089675536221329599468287,461828554846790343225611008,305886274800611405442913025,24015403004543193405155310282773250,3723878399419406482655862362883,372366714822651027402134276,309522645737434884140307205,116241765126,29856974740725743914863152077509383,85080896313544063617944993504364598025,34831632655246777520907,111949288204,2466271563903663596975080739597,2416744296976998214634350711566,2416744296976998197031158059791,1246944813012393125806699218289617168831253,691534197289090753966468613826046449029918,23204334447303388507430738125689631,3733733552221550857218802979616,3723878399124258614864468775715,32470161148251430589221,454574999821002989960434471,304682956502802060767793961,696981374102783361978372380764608531010347,2179007819572186580172700783404,116241961773,29938104371886057809117016161915700,696978714916565619247766071640161929794359,3763492480381354750475570647864,277154422952952319776017004200585204541,114096771902,3733767409819642805337719968576,2228558062879159615250573431618,301051014244010657772606278,696981374021574484519590694426090201551689,2436495720376259463439580762954,19959772940113096557003625862894412,2436495720228595412469614744397,23909826915584906826575,297423793991242611088888656,33649779844097590301522,35420667275173707649876,36601258895891119215446,23909718829193849738072,2476109802223759500190170059609,166172485690399667443894345174160053085,34684040540910610682719,33059484033738884518753,16772098722737419833344466591986353492928369511,4540129834176254825,23909772878986988360554,32321614270791040504684,37191554706249824998254,102822351728,3793203037191682791817545257841,32026394321216353145715,37486702611429177889653,459410703171527897864082295,30506011840789780536690616122512248,304684728561435151883965305,3773396000105323967916474635130,1911609144309572045044376441723,126291913823769722113052783589614359421,2416724951802412891149093475198,51428123567027524839850428674314467892030482633129662315008895,51428246145719072950240239053645707122446374681106950376428417,51428246148714055180540591858774608265890217659136870140121986,51428246196610387731380199390592151698028547522870873022567299,51427902869707785341284795869969365736718468418807597270078340,51427902824808628165432794594104413069633358701202779634176901,51428246196610387731178750235370693265097861309095074831045510,51428246193615405322472435841996806989368272149878263019508615,51427902914614251363368163572262725320111141552314893892621192,6277865080258407908756700529590600561160055554091957654409,6277790239317188058547339425746765617560114258184313803658,51427510547859457323588227047072674974038237686328302247383947,51427927416582145507397252265300585365455627986162112437457804,51428123576011376341171122133720060605031131184769751938536333,51428246148714055359060890316309291584460911778456550870651790,51427510505950166497885054857265462590482352303987500632019855,421299188506336668185266399412275528103399267021033417343304504208,3451282950033953273273116559581790923903590328018299035001002202010513,421299188604413393664459535318016281764536597620488232689993028498,391706724409732243803739027,51428123567027525731896571498460763655252702917648011584902037,33945143970446965805974,34535439789602838221719,29517817271173190390680,31583672463447323906969,30108185121534821667738,31436639013189729227675,2525627403795174722186083996574,360275538129065881879253919,442483380261475680100225952,336094070185619924984599457,355439244482743809409618850,2525627403795174711190967718819,2525627403795174711186672227237,282918750245189330402218918,406215605402765844656952231,406213243949297436000261032,257528946796054668970464169,301051014243997462827766698,253902021276796855387788203,1257898213499503969488221246380,3723878398533908715125376586669,3723878398533908730530352501678,30911660032861337989466484223644591,454574852247050402700891057,493257378863210619048629170,4090253029095270880087980479412,4090301392622498481251604566966,4090301396164705704361229620152,115167761337,115168220090,4248735956100614165207198208956,4129915477421837873158001595326,113023030207,116242486208,105504936897,105505526722,475112864947218479671546820,475123491568991181428036550,106579530695,484794307758040261008233417,484794898125908214825685963,489619974782594029768020941,489630601404366731524510671,109800494032,6277802213400281116596536513521732347813075532311174616017,6277802213400281116596536513521732347813075514718988571602,6277802213400281116596536513521732347813075483932662993875,6277802213400281116596536513521732347813183623100278019028,6277802213400281116596536513521732347813075288218786960341,6277802213400281116596536513521732347813075501524849038294,6277802213400281116596536513521732347813075505922895549399,6277802213400281116596536513521732348255995552861854667736,6277802213400281116596536513521732347813075288218786829273,51427755762111772186059106294390288879807989334757627909149659,51427755732178026401066218175201517978529438667639461158097884,51428246178643781390015916024325856203164433076866000354579421,51427755732175102907158827118770031393284714562534758809080798,51427755732175102907158827118770031407793447945593568961532895,51427755750139150773044349588465702730196198837727432424068064,51427902899642627430911643754591774533907302479271844902114273,51428099059071858264685513623011249773482805677897076589237218,51428197138786473681572448557220987393270557277209692432798691,6277802213400281116596536513521732348403569505451531080676,51427755732175102907158827118770031393284714706649946885198821,30255578934535570723814,34682797512225863111655,766318296362252514343977871185168608604574182974723050,766318296362252514343977811751957316902034925770019821,766318296362252514343977871185168460796434412675044336,36602663928806581244913,305886274800611398999708658,454574852247070182097589236,1257898213499720155471990952950,2505892906980683546669371757559,19797969280834683930549271726265337,272040779628483008852366330,51426750331286098718768060176375038585995300062466104043541502,6277841128804199920586951278052640798534858677755460228095]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 609328225907523216754354822192498842325208103322055187138727169934732877845943183813312753903552006085786772750727945349264272854747742467671873225264803348284698240173161790806801129153938879491141147252966206885586405666636247668083100715263715281351233432698166608099927342600843596395520672880898179536154619737868767903651322753857744671326789576036795949151796687927338387286212458082907841408717340224765097701782841475362196722514032549005423821917210971317492819866091424352995904123777958241047244356629432069946012910432910708865723536574600142250443568872975659727850324119100144064301340504125182841904542621248787971381707537340118352086870848704483725033017185085022578443745710609167126481349598890464064544399358721618606220894848364372187274560675123961489683420435900916571753914079286004858769331875652731279260750687474092121333168706369287012027160018755662901842732314148311829428834292801188570370636261481109744166577461475690256552479967572565970292829234869584464810191396836912452021973784215458047534949402265774065860823802452844623656656775801764967701796896050591627803200276625484357699665094937813664124854279666878544492061968834360447080261208389641085860829993237813120378648567900857296902936602114218798907171340408507140940700409922643655139913043811393761001008660521504967856855972039149457128331621896518818155096890467018442293357360636632440569831729217004665290618484841858407432204717784448949521891843013512772153198459918677093956229784167058552612692799690150153030472424265240815688857399700393334962825928474415592331596446856241675810173901650914169953825919412921699254894510980353493181963254295625684015643826936759737411208881660098427785706523991716595020471556935099350595106897346001127834625522165375979419061844364309807188041397740581150302794116804013987401742180792484954737909968225392159788798965985167075091287208835349537819173448523229171043526346495688923027959016130043100782427206027379459053123991839205201855358287656318260396807192854045036877677516538597751107130636189719647538479528438424924630374641516312497612957053671060766191392107252077662928793268320958555250493096405546158373074861287525458345117933959024630264740342558662471028401405441124303708309309695364480277031030980099341287526974389183211064885353035151103507637909456749240489349829433848299804601783450386003958718354194503381662464872969781583322518782999850993759030842963059044246313324945952886440716588134353552223412195354394828437110254936291611411117905973987744636180566114470414071440636460847072430219371928633342111138936166100459937616131191040907375880829451920910285315461171561684529259156204654956722785050669959207071755544298829100901284780191338077902053417637499942538139920946840531072558897033388947643650122751939710908171872678209031597292450148694851700796509513693447906821734802283386383481650265308134856330550522094143609761415314901917834559308056509480484180560362548371136241558062093899991280553743356042045835979192094558923542719306775026318942248415775339989514559174374418194960729229533392367812138862543781548227412433565827167597842280103931060014069676829504813993899863427300606772931957472603878960493807655201542170904559952147085652335412426390615471750484353425257400824304334731292311110625891106716669567305137412093373234737641978121360848588516958072293962129631484662031801316581607540793853987223003445273793442980970858260363287721215555616186692247559643335221328054986863209166945666581467557268981409580846099506645999271639357294755694353384364055911512567361639449382320038550899858623827355524873715344208911904717389470786260891108630676199732702843279323919907734222590776903257423666843348005741860371542005600502726622801066314930115453807716505881452222276690199850987685966)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [6277790239317188058547339425746765617560294452746943501315,51427216218910718804184008544844001111466841760822815691674629,302264663006639271734514696,3819512132756706314,2416735833167861145145346495499,3733781919733761615448401384464,6277802208284534753209125704729619854309928078446639223825,28272707685935907631381742564741396350815333578698119527564396199684871186,37192960029468036305940,421296175056100065825070868361243931896957367446720487873609765910,295011698492852656843920408,696981374102832883205835612903788915725340,2179007819572222628763344966685,2416735833167915194939288753182,421296577084850274418890414656569646400473407062046610886902453280,2476164203885642158507327034401,6277679483799572597505866558489629248178641010577959588901,2476109802223759500195002422310,295011108070930515602576424,2773168248785530329362929947689,2476167837747515523384649094186,2436525944407211570107343934507,3733781919438559667073521161260,2416744296976998106865030304813,264782796933714012697236527,28272923436276186159383550415874723710253288657032255413994908246527480881,2179001772729533281170834887730,51428123567030448913577194892542156157203881664874215497831476,282914765478284221047968821,411048357058066173695497271,2535573240645593299669373326393,2535534551182082527845830923323,51427755738157394350348184596843439973436439356578389858489407,309522645467100146088776768,26566049920812311680066,2535534551182082512452667872333,51428197180694302738029347461742478775857662791513984734631020,10170294133399294109311005329875657360950989961,101209117835,309522645611320888086336664,3535696995859217580199873483930,85080734133502651064185549435918652593,27585226001110549700297291700278451,2535592580064181927611676497076,11419032459888644591529254796470768856675816633,277153449070441320806481346283101099196,277153854956322717085961296525457659070,51427927431550478964883394006605632460680215382668780730881223,85080409565402373451361176314947867897,2535573237251068093545686406420,28272896461509732634781310667115984921757571886938575478656609684890621209,2535573237251068093547833759003,2535573237251068093547565323548,2535573237251068093545686013213,20771643794929640124771005441512736,51428197180694302738029347461742478775857810365466594812138836,127330048802383039343291160303639774309070529932375641029595942709566141129638141865792869,15543218847947148357335346716752902137337711146159785619687481270560110319924099192204,231612009173974617667252563504999884993003248608240260466873315376238741984680,573439731782823619385164548896166048114899838958969613347174245643421976739355721099394597386791272355317,1245246173674632953783927088477506970566592741642638841,1662348685644858370594511656255870972685627307424006729875566059111289194400419619156120638975]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 47968012521868757791868197636579455232800404363116377725688371961730491252328559585686511081106985459490617374988231230090347192765562602524727068191664607675049853265024196599303271459947898475531072887288266506329878449900135923635438263428591736246500584808919499510858209873597353775561218362326960468626098928114014035531164467257799182052041974967227251653614353388987149307347186267800601525697290754970653707194227183182340053660849401529443198785221606689969113822057107080033798837948799683351947603538573478183525825846187633464523368693742145127651216963275395747475753407219043282193771160000917016951774459285126512011312358854919573431501660878615410298720820814692577427257920220672483103312783816383711138740540240824909861326165553021424155365882178045700896017387611369408971556176699952817192329722626795429318112965203213458902256916364142668361407944684076801919088448919481609178303812431888451588483636466554498276199401861702454281273735920377256856056753681139242747091001932319617204739543464645415397779593690439351278913747164104209872780119749778829212281089248087911586323787913274770123186550329962942621901652826468592477761767022526776363277880861566531363675416536185647996847173314829408531120671097740395547158742998605063978701163059545245456081467077348508713598561162568171754474274177911625564677301765487834556700322684546090047134204127036284573127757698197962048165936560346508251127123684894956371428976034692133541854991552579975904580550236822730867216612093594417538241567549569061976864502449543739458375425462031668487285064763047972928328651851468939975125355929339183411642745059882499480235733324660261881513952455458452570824196798888656788418672578818109536375810858570461121953863187719500022405604908242190044959651518942743839829339318279456941965376185170552520770025095763447593725057269009164268750444657201759815368204386777254153233973585305214578277961344451076630876217349442890272472682840179178064156040275039425767739555182940290584883121697783874942361530202779936461598206819302516142970955820072061999091815868348538336045100848368302330389529710854954493180878803646427363751220443647938595083819738044327127167520276680522825145621202888030473594763100621171862121635442884921352113823172352424244213198680387942120479128358649976914055398293740772094048454070419038245598012185098570452283528946815144815020016748441730606039227297877827304829431657305193513111404856250465926001732749061744718727369411740595008851435552141286189457245975420716355345012803689625458618611904999366674886716086244579569521599060180623581120846386581408119188475908249307858599313070525125023960876312762179607094497371706606727071479638232803769548884986740024216160083242348053481548337443533821793435492652053121802628098703830728857365911561238982598449136304365117590962389017395126633546082150241223128982671734782912786365985295310877691225166175682349453217830391656911965376755384547007698027190660740874750086413277941144075387228460960993138)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2179022326682310212490449524305,2228539928253725423486414493293,443691420259010822885676656,1393924860826250577417471927952031190259317,309522645467100146088777353,24015403004543045831202720606361236,2238416850724273468736130881176,51427412378339949637957878414074881687212119391450412984080025,5709649635919088695126823092459069639368414876,51428246178644877917657327775065725514431899196801249411634846,207956492415612832534795986,13203092067130057774983161646336515643766773461,3723878398533656513547049146144,20771544701697615231092398992267041,16770857370669050256152377948602193532389824292,85080896402689043596913945956034844455,2416720116099134432634810799912,31583672470044662273833,3114405127674331008089093152964470326534438631887736084282,28484961778804815501116,2535534551182082505855598106431,2535534551182082510253644617536,2416730997464582686614689027905,20771574454571847336582542303074114,5709682307679990462751960078178052320597382982,307092543226093552830650267,2476148492572930182322506864540,29856974723800044570495395517994911,51428270746470228226077369507922668498436368198706532661368736,244588337076039802588686110220977739686,279289906678997778231400418,392916535835196397548017655,15543218856994509824095734311630493259415538994648530091908368638534215559304868829179,421287938713895720704147981631971540506565990892381798818559334398,421287938713895720704147981639282781261213515833442912384132093951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 891767723705101238743175223284521905814474233199544394945781141427260092493271609247057782017916131947841253764927815755016914967325195443996745939784883554439327700073537342182631818628302373810821128776289723656577322561546410978649324435292264116218733837435053752118774470818770413497594543073766929761267220628536198700080241537087502068494916598957782053170460837587481431414180823878737134152155767246860778239330264700822584915399813617710216792238712211608391418793313789391333278673655089039798672142012066729760148754863043065750236554103621227804487228967658453802383961085145964031033349668575566754869970911027940184962362291001104049103241838242113346949147578023304482213258848708352594574287983735787780708580612192007030081736092700891268391663243736116449400115535717880777449386486596458241214989926823975631581495695440324868093950423964599873249751503989691371171009069340967880021513522981150814799003711738346980670680730081229095426527158273484242079399499518198460582901855192830691951713042109190917402429978619486282509113133069449839741820791607411781392526628231964145695160853609812557126925814314525946309646303700282742598784817434375874852269708589233030825888431027044846489022308533072188678504355109130575997615694668315049816352526680747033224148917270205049169122606236446329479570271352712960256577404576011910784914754972524091371054590608109679809910981174248068958206701833573193566851852289785928173612396031675901946890165554023840958725026439174107078442454996328857311710938663951662436262587695533066274055558830394428076528444215925948256849568866187403727135015200036244349680966744281614827520896823350484116565561466637006275941840244543283253799708753248634260535999021701840171806477088466034742811788961895354627753795401484844264193573655627812183747915337984409606753176243830377319380225392282613115281753834466852432232650757616584753966900156255427466392101318045707940042558260486885013374583367955477870908999480022249283302050793703397114747938064519318455367871162768579072990267581023730749038104811893298047887058088868508032174383119083505428506699032179711908847880582090510324307817706610826869701917021287702539317675494165549054703487802108924694766492838692071332152279119466290295892956583091003244850751114714912931250111268008246983729204258462270809512057873481149809508548154851248433777267129215290039677453521933288119458955313590287271966514632657860393555946677436385394814554055246290376532768875645980189975687739563254701163069338019433260333591090184241525659740296294898124262744715635039632682871820743194911227883809505172452365502737252952266674670411125677812740880948016815328060331236469975157602844862603204776397110529970565133431839718703842555707378830491407045817413550946249885175060961858545235406790903609448429862310803785345363555632113255163724874987550892999737991715324896061245048194717418350619027685623763841648547689773020500493896361010738847827216)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6277679483799572597505867207635682542043873351355178719233,309522349868830605951539204,80427868072397680304756257846635304968,277153449228916991009307096971806906380,34535493832798366832653,36306615475246240864271,275660470546840765208893461,6277802214496407344594713702174495972350287797053124024342,6277811198713105652324427670962896101942350421275652167703,37783490024808610928739,10304672454428764718536550725425252,10304672454427731070294098092791909,80426732138609165279380033112810231916,658865095573719212305854200108931993081968,309522350535433726526888049,309522645737421677652580466,2535534551182082530049686673523,2337458098201018016701543389300,233349987663883286235322485,2268127411667122595333709863033,483583020178604684298754170,357857391305911442713319549,28272802101705035855884963137358210043024677244499496328519245584896661639,4040787420632753455921579235465,766333277378483246241348352628127423585784167526602891,3733781917667456045622029195404,309518217924320449979717773,696982703330828670540887690939094567000207,421295371660634727674640871561319019268648711052185804598603454610,421295371660634732424833419654415853524707710925301279430498621587,295011108088942715088803991,51427510547859456386940593825865132927744728484495821030856859,2139420334093258523610740037788,22068380863841420033864592078936221,696982703249649489134464017534816590239902,2238421686427551918456736684193,32911838036754411624611,2337507670653596706381431478437,85080409585200949090504828480282990766,20365995605281247586097345128962227,307094757591989314265684149,421298786673733908527850200881980124144790103129313958392015132855,20122596786517113258000764537804988,3451231934370430960237229642165612816622307686850200181051166555412669,696978714186309683797953633063040772675780,766338027080398610087587529471548005324364977771157702,35126023839124121131209,2179001774795568621825156585674,24989077512599129068293971209984203,309522645683378491520424147,28042438110221288937685,229723652998943799147043030,421296175129662840922723469230746181462214956594597431782518593751,51427829324890888611345267420933659422518711765278615038892248,168822178809387606603971444087015479514,2476152119645536931389383809244,4130035162553881429700299626718,37192905966481298561248,2337464144601255746696218024190,14118221077468883868728607644391686,6277865076971099660531698433543103402025523946194440853774,85080734133492979066594167933251492126,421296777952138736616816378640932695370607069268152106192486045983,2535573237251032055952574290208,264782796933714014039349608,85080896402689043596751803175309973883,2357271185524969736273956116860,1897365582024326548195007633894519983688294511209676697136294501549365978188781970,421300192867110314927253676909455519121315050199772209047810644376,3451291179163898677754566983471278566471231589975727605796336624245147,736385646435851453441022134830014390995975022057888162,259947093583189105867266468,3451291179766500450341287421990887235627418931600765447830440410126766,15543107675779689795375154002229796653088750715632730533762368887688229632442010737088,276876482852898333780482497,2535592586705766442870347635138,421296978574087218628606964347938305184132376794794635154884106718,170159439540721662544622880259696237023,1043081791788845885827074132028089893789379752103384685238328166520030231412228684880215841269,127328591704343187472157923905355771128288443155516760997723689584904741754105798833936895]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 157682539549516632565463702115335229383743379950565640384460818888165614277674670533824664413504045990346560925187242796083992086272698212684946795402574918948970744280927237527942617604648515464341313828638949740590673869158587889203126434385009418933162177800833676111773963439748430165753482184397767143504267195408335703479674162787392300506490039910781441306873604880490772004626632197333947232343739864346194031252738801742389034841475883371072572689309114983906118301688208260489161276618255515462680287335110021439061864778713385033417266775956483167493719082315207954763874091673384429735349101512376491773352832996653135917078950836308739436496915935911792084902723089909409409876016007999710086795659688749794142308869353118625011920841363048371505092895707996413324831698403649244547168744266444925735662772604100899322651613706564329597211770102389322024377496732198949943611491892249202194718927430325064639989519676971557534583836998893150377334787781272598988078908034922492201813654653164818325326471629219854109805113881712000179531471121560076085585153220123473845243239034543282126916913600297014162850473175361592864920642104918376276116547121075367448059588490944237148114705627626864928000263802465172602801789487105090492155370013575281442695813587878880587355655054068261872579353544060611014643727999854126818460334008445624673804548121418732629644159355613990177455946126035741079938925108928639950283671420595429990077572470380306024628488115558461296932410069831094889070390364960737063839583306668761129993496060007730100180635515282718845188714531322522956842532010124464759478003301308336709885095431207109669873194692172390505525595606187792581216199453092801970257923626400692880264285114749847054023104888393982856199851452247732691492167004858880645506326056070516005168662610476804940517898592188319840686497739630757695516746869622941382400020449060772700561754201290042218907534061757179166138221311077543007143125487623517271324915236437128700363890937102501388939611851199858733315751563088121930172408949511720381547160222453244381736823210790111722126097514157242001293253109589875693076277426863956691542197550897327231347972260597914778438483666933438863116308445700006807759008765611504455552279620290999125319656063560351100563891600036974809411212145851865722082577721804344156320554715993500050033042883368563103115568836692183234246681336465848699539962053548064201020318651354302530784163497243363078588375085439799859609424449745181339316179636548284411400884427768617195949355554745383018271785207004388396690154525506407555866473124580957046049175675577303030098546254549884487161507789094558478958581041377886279662111456686200795949089801988499754910501009658806522886574762748368868382680798712634429423573207902040405872336413295576499703510769853181738734599097704609412813693612069405039687370354782098770699369606283967544873981954350645925403043153562271950690094624059699170900734845036482747017475502273433710285735470704128513372035743635080626086467963053707036623061912718299850247990552015228293293802769867561230791436286825850767096000753821940394353136000990197964597791612487714723121881645973520443212579972)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535573237251068093547833891392,309518217906306064357268034,30992789678531565876414268742539843,2357324384901914691888170342981,99386839586541939082602010787991509837184241900105,231612009524453924340210892809389646419099765278945595642898525822212432501475,2228539928991865430999741111012,94766930661,304684728399169195787819750,766318296362252514343977811755584242169018583593818855,2535573237251068093545686407912,2535534550886862549679277382377,30506001937269466199600823354563306,51428246148714055492865361507493030433675221414346719906536171,3451291176552354561784150703770509935838019807645816503220169807796974,34093618750726335109872,1881896165367347602613871745777,305895130084535885419649779,51426750331286098718768064164059025940742918773900479024110324,3793161928547610526922280999670,461828407020607583086942967,273244834714925284021345016,3050424501049698372587767831291,18243686561005654557808087485114705637470837504,3423140386208717570,20040902584573217726409714872490759,85080571794990405781694210867874372364,51427657673417324843369041854412481511023924415159769259875085,51428123599958080668837966448487436589087428461832206655200015,15659902110184457077041474588220187,51428246196610387731178750235370693265096975847365138263087900,28272977344649581434152303836809707461636276252821439662183858549470567199,23204334450932379557535878146890529,74445774203715787254945616538280205090,6277856102254028190981662249339805470779646972600161442596,2416716488878863553430177356582,696982703330798934589699265315005591984935,35273309543754053524264,766339488760441902578750718288666467788586918914333482,27599554059083795340079,309522350535433719815772976,308304126439840662987021105,3525804365175551058874964515636,51427804697198411305505618150913861882970173673569507016481591,10142413177601617588666006243121979,85080409446566169586263853060223277886,36602664199287515421504,290175846811524091260214082,28272842546561550253844198801736024544466802525793354585938482426346249027,24352620850743750105924,19797493857452180447155474391046983,28485195987994196286280,309522645683402684265077599,37634781048553328581472,2337507670653596803153755773795,51428221706615112457863130732845011136126422472349304061467541,766318296362252514343977841474607518145448606514322331,305895129976429699126926236,309522350427382521722149789,51426750331286098718768056188204223880740618242647847876205471,10304682343441378528099473394310052,10304702164991035805212681543064491,28272909951363526378155838987116241469773032134384125606423768831781804972,3050387024349290319090063023021,170161873994442462489728432251130289072,3451258265255857517822946873626991908405028641227122136938984139692978,297423794045288006176938931,2466271568626570575564973415348,302264220284781517201021877,51428221667698613349478775362099369506717009956301182973811639,309522350373304133230173112,2387033729982914386746694343612,51428246193615405456276907033180545838582581785768432055393213,4413800345921788866,3451292827280098167709070291016960483720793227990521209902395005639620,170161387176995477069626962895728024520,30830500685096632955841576960924617,36159653829664943250379,296214868243694366139259853,295005647204103770776640462,421292960468849802686582054470931312977088260685972329988198013904,421299188604413389279954623325307527153482099471639173722195401683,309521760131528181208062932,284125314881608709078588373,421293362203360867434150939968101430781647726683860082811611683799,85080896432399606901774991719746804699,357850307612056555664677853,272040779520321841877621727,3723878398533872664338930375649,309522350427347328759077858,67797524626382444011397843746247810020,2327604145616478826740408556518,264782501767774641478081512,2268154009510857614275298368490,421300192769042572932714570511579577644352269763213308720399555564,24015373314535170207209913720806382,421297581543715605474169084963936279009292691473149891743036251119,31141527145605099002866,4549776740750834767195380836799654388824153075,2416692306082340262380816702452,3723878398533602450560311925749,28272909951364731802407303595604828835141433024651611768345676439123958774,51428270719526714478836741097028542690065891535082098896706551,2436499348039234091454317665272,10385851600772502340019491095223292,51427902914614249713096683998075242748302015380402284854025214,51427755753133402876946902500992949994224238228551939441073151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 41968863033884245594182810316600840099191428585565641284577606330875898294110631630964179068528033973879292806202837558488472125871187212145974347915703387520061136632191966020171101446161053577383250146594373386373965716356284043207901153778656211573265446166148276754902744326436650973566696537237111248457827980664412758036988571929179357986402887433014713886049308903643133868915151517876102899738589103884765219432138526182242965572687413178025211988377834640849971261583785467264593144958101233029576342972806600528742048411947876652959781681375069154933169363104082871194584173734873263691596056714172728119167163565634814354222327786011141586354158658588197939822391210436042244273759798842131106428936940130322338165149933712189273334913505885887305359913171709261646696260239981890029463252583073772823124277731550629618406844096796179395090138307599859659707902096468949131141831723276235978091059378510255342232659503758083051676647028556716513118525481681221769104048129067205349859762337952795433242913999348364254565314421786683617750504637434861834252488524952376798619151975784379766504450094688502008093877680800912773920568920070680274225643985660345710165347090239642268777835333275788398399545406041069310678311995921938539356793910726543392638246151749864442977015902897660768627748027863429719196107652725613119130428697150388492663345586590765965268838613669458195548801564162092116116449010268331837236145589739242940407693372955835256503302376992630070853419551484310915462746479020370119402791590778312134446001473208948219962959888089058957018105260404290389153344474988027110962600644846042357744655078560750370533450231388916666879879678027960725061131922937746578423082185676272537785276906757782212362915651214306112305813629575395166392469659581362799413460195676822696309144112358148172676390135301267074006979926062343567655526638297241027800922695584525273228063298197226685521667912810171769339848611293858927856646368033312882775437382922428970461153138335296271617812451452569700674999944987990861373976167596084637468147362548742739525756914864422035662746425605408275735034772580405480254277658771402504968333088542498121536256441052287438997821171351054020398879718778300896104368957474253793432374708602961995486128519089335586293081724042932860327026702957016052283325290387584658895299744275897797531517617376400678378270785161280180460421764863793205212867948513921508129614016446024492805299148953765255645124228374628741916859253766829121468262124252093748430279466880208508845711849109834018171195457475163537723770450466239329741037829996802242407079862540487794779076762168513303460649938650356450490240993037695514961163334221496698542289847903652080749530380592829465069189149201176984670937355402364440845345379404645366941724263611319829328543394301867158276381492869222142797517518541381432013859866657327098341433175789053348195029453060556119978012212218006144445455451025960982670736636387754597642533795152028664555019035852321409970701759104437441843627503920469966439388232227305614943922485178821894048496164142190504723174921642622076295272334189051283619949615633432179490649695542147762975605993953377378753005494948812007159635828)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6277802215958667207262366661564993019930760881550939954176,20040902584573217888609682013232134,297423793973217213431913480,308304569197718433747377167,89160208999415068875269065192547515838819347864597,2179001770811017847711100738582,45677323562220431382320058271890768614548440292398,50624433754782800789179630806491486005095138165885326672567381,231612009349214271003731734144053691541544334110116192712550976810181917842600,205712377374097511735704173332796835429092302663700096918227197110,6277679483799572597505867288695996315188894087966207810752,15543218856994730464299258272466572814266654296932290460601945538978000889690643373299,3050424500459348492647939054851,8386082106241005575766353622873513864410602766,33797822254624552361232,276871759909884328860097809,851203624105640152633684126494420339301460157862161836769799800641964225172202127898639822918057778814240,127329805983600133456939768011790283286436344337270585893880323648341577016684528399949235,85322158850979660642337969434154477666857709781947169878317243488615295743675604539292525275509413654490001725337218766642401648977662090424799729950207]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 450705940558549120589383182830384160108178224346629040345401779972045989759083209654095834966415894401643914158052472483552632514635199694132581460673032131816285129765530655575367986675881265982425263632511208897451410258819881172995374723027005123873414203495427959606539460899973468097436450373807088432450706378387435234809082570057584098698049205096138264501477999084247447491298298120247603513602075096432481254265274408562102888618146839438573318783827160067868083131018253811038394991381715954415735765947940400788031444071555797029770022857220065379166020397525355150920490142543176244920274641618031701572553582710319195241735054308684667086335781074691460948614212899659182133215280815904836808922115326334627784288625985221074805283558423915571953392079160807883944134922284446593669276624865205552053795787308416022633387377425500022046810027212608850131962872976904668903484249433097954926254496228966437165183642591631749354869321116442088031168942319070144098705361518294531364431286758148781709594118536380837462760862579164060281061065750672888640068669509221535342213910476332152914463712358839026653514696444967778704003298442354490537046252312213162955938378509983319231812704105581728890042331355576139181960786445369657282065250446418706524636819092533005571330293311991250594440101478272706568238779415602650749227740399179677176003699199169003990552212978930449556864371232737475675313766696468737580787541968181696599105218472833315097199086282660894154022214160577800804198618990822861971462118589306578673636299947316543261386400696238939383575623667135076084765301989238001214632730472677569254318374601078486405191664177104459674206710515100523974653710677841930693366206256283847825483606302593429481930179916197203867897557051262367300650026562347862922579913409543631959860178017494397322687209508431829496145782699583203438053782312958065158485608895351752963341774924544873389155526703595692042751228867130128532380432683895645570580586913242388090842420382990339225810102966637026555637094307461210581255541488560964844940258018607656744506406845138586477880493583454243400053374215120345878466004810805225780287895555687696601282464546897134337652899973571004303501593959138638505231900220690733425673455262159658763928239594377130030054062713462990329683898950214007557737535725153037631360962770467223053153125717627849936580214329799923880151699589984252767014682831359465779341490285159350105860574050884997940653864765370691855003891079144191156814549372261500395963915341577999631633869495510312920096638889114497287977363840842905746744539559632111387140344747866801271733182902359282744824231938401101207350155795231577187771033559303179102679925959029166961178527818231659016476108861458286609167744631118376804093229454304080241721478939688109007974635409016)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [421299791304283645894175458676712484438539029952985670436364000861,22717170333583424771511195684871775,2525627403795174722181788507746,2386996253282290156061313080932,3882326258719940343936451812966,227305210955813388692921960,37192960029470452227696,233349987663870110350122610,2525627403795174722181251309173,6277820180004793601989585125891090186368954598112890232438,421298585904588022323015181963417602702462232449536282291743268471,33945143977044304174717,6277865080988846500654489638598366939151304673004824600244,766340951867732887775873788165282039329385645574758096,3451258265255489676987137103870969390156242992918778057774446360698587,11419370021990634564028290551273821156188397334,307103759657210868664344345,51427731248169064108950322158683059459173133065729455594708762,307104349916928658944433947,2535592580064181927614629715740,766318296362252514343977920702770031995272515409977117,766339488760441902578750718288666467788549535518990110,37340443892473248227105,6277859090295240887387545820568770691737844172617669713698,309522349994931395518701347,51426750331286098718768056188204223869859547996353236921786148,308304126439840664329199397,276876482798848542256013094,276871021877967608932835111,1911609144309626105837728669480,272041074776381591135362857,2535609512847994758398760951594,276872497851709278186282796,297423794045288006176939821,51428123599950772224003678712688886040286015179716572002688818,302264662988605082016063283,411053227052551430178742070,3525789856442185959491767672631,2436495720228649453464509325112,2446459694656197445091262078777,1257893376615922043660958736190,421300192769030595561421234429439168896220905835124862144172302143,51427535055806354309098891818390383791511050633889445571764032,3723877189607999037300553326401,20771713134082639416493836915121986,3783298311641415384663353433924,3763488853161210071018967539526,421297581421163861094184449974783994853045727960179438283241332551,10385831803404904617226887637540681,29856964834787577992600490628915018,33831970449157917228006705197621067,10385792185693475230774514389131085,33832128924828120053757393903427406,20608176124192823071773857920720719,9087618921352024811390322480586576,51427412378339949637957878413669183973910294224927029831442257,2446399241280910386793172639570,10304702164991035931339861804752723,10304672454427730908151317367922523,84415795379343029543531424819310108508,85080896402689045958097187395152944989,80427868112026271033429461185101340510,1241490983080968519200789682732888321466207,28272761587728089151318616389016442188752818638686468722888207936496377696,10883814575123909774813118309637147929543384929,1023691663359497750948041213714282748485474,1911609144309626105837728898923,1198451699891823006217954697070,37045548195469024042864,28042438110216990334833,305886274800611405442391923,276871612173769171545464692,28272909951363526206507353828821197607948507941040373691261652301910417273,3451291179766721048875208339289108792218218785050355641844351095840636,3783433726238307566280238636926,51428221706615112457863130732845011144588903209651708284411775,2505862675570295097027421446019,279289906552890390252822404,461847149182795861154799494,51427633159473885881653455958983781500551889747240722183266183,307104350925728376260304777,51428246196610387865184670581775890547242857158761042058452874,430393531643407235837730700,3451264842251964007729323289653085246921162618596772628139129980624781,265991427046897935565856655,1267796893830737750308275658640,421296577084850274418890414656569646400477034577447275316846567315,51427755732171083643840806243881097371357123360038696242159509,309522349994986371368722326,309522350085058363916132248,309521760131528175302451098,1065605694123323202886403400936096342299163153603370910,231611126141432219679344563004420610024710409446460417439119457370678844759969,6277862084179739153638055861942613827635694173010762440612,31288920899224704032679,6277799219879061820845383707745058158870815248899890257832,51427240738839372658405742279451219864307355002621274619158442,51428221658716224063435594041513291109485551791012206504877996,128285918086631072375123740034365038509,2179007819572727036320462544816,36602663981590121455538,85080409585238430070431362307766984631,3733781917667456036819493724088,3451282951440391968691902813987598392349237982969377243978357240274873,295005647258153567937765306,308304126421819668749295547,305886274800611405979787196,6277802208284534753209125704729622273489840971801179758526,93547390017166484226027190053900120487871682748360,696978715322273227605948756215245447372745,32322569069099636367306,28272923426401551632179843925241358734540027478867900786225448923388223439,2052668318163444066229437635533237417287636,6277679483799572597505866477359990833572121444375539785685,5709682301696517132684382194459074923416297431,28272909928319029751531559663428430906689548743566321029136257435166875608,307100807313368986607198169,28272990841079769491482620623844105631366118781535289223497924298319110106,275668145167014355499392987,163512407106055497606972960848680132572,290175847388020042164215774,33832128924828120053757395245604831,28272802098413625006761424435903106429106698199722972663661235590063759336,291385954105731089848115179,93547390017166484226027190055080712108589094051821,2535609513438380717723344642030,421296175129585017787323436886009060175139216685334205415476731887,51427534977983218909066547081431355992600649936003031421460467,229723652998932800272769012,3451282953449089046937084490481141192079731178918629312605234606153718,3793203037191682791815397777399,3050356800613450073411470663673,309522350085040771729629179,2476109802223759500195002753020,257529684737870812538511357,6277679483799572597505866639648985477283251650326177292286,84415876746676813796792579657793773567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 245897108911915826026422587452436809766181810791767622971417200298542859400494949670371165338192856095569285513468567989310242502973107709981321539801589241607818993419580493222288088765002132190149882586738115713164813211933881418006288733881215842100951470388420468915677660568156640682738558664323060343563485342989734656841695876287966886123291463565291926175823687859733186784341986929062593749565655208888717640764157358468999169945637679521126612162795746878928056512212401866985266022551958186112594119459570410951176082458047187437258818367864612719749036203974009870295814001698955360665937209401700271072864887909007694068682557750536116652174865119231965258203893082506196347787968000713173825229316869588120281905126212225802433198563524271965382058837235848521266359770091557464821944111239381082031449331720266489291197294333119125734285898969873041539889870957889566553832089294496426602048297727010824688820226587757250316057937111939001845394326833636096952824885223684264621110095930784238452854046442594020123944115302186451625877828816116032397453204173127450573359944269341144085067309690587946830814638033697240421445223323894911368393432850461958673568205075622368061547845001781051457354056834791948460855190879690840423914763876019695640189397032011947750417410328025442396990317342949277333896082327752747503819791066453467311516015926178305185584559441225114301347132967717476463887481973667435018351044737499705137418256941444938947946448312473738115979929818040665955720612839071753440040755898865827944593489921100185122137471783087166308147034205565675233603202717954618430707318266958043945249593799425649722711228245001581272476274240160706283133085172306699505562897086823839996860136832313606215866529745575333677046757277492105439686895302784550313316331204330275352164837799602106179198107242770282326320361246484366327898733292175454524454701844906387190685036515323535248218406628881360159549427080286111511888913924433139943652687972189226088377763660484606748325689184723959334338320638861226785530015539593053625073187694547724074753825820066711858943138393328109196050329804525785121445451647212820361762945098781742900298375421238612938902361182132595912982777583996312644618218827120556933368574747121956765253641908240650140781023011597893548912371064699850111991075709890102131061645581058384100058683199580707307105229005317076217963909061914806719757124625813070939111891991562472652563952241351156976720813178006357273794137783156369599035776845345902528221237660715072079182708126438340208214189278551512706097366567909179683592204740201533141018003630661584611495437672455663743577351199743626163424216438948022836740575466363949988568080529526883676086880552841579516906189556309806494733044707586057626252826325035911670915279665265404409030206483143551228663001679156369129070712771427391514452718874049585347423549216316223559231020007671432356240367325197408052565452286743135374016735120991151824067605730714562137488513738156288421255088743682183040171096336569511311995277317963157382728840826639362431533940505028955931795225104210849066090284354481632882152105195903556001516663042426918719421392454423319011696981049894914383255624090630229784443109165014387071136929092121047880938790653496030814481262657765840255037268465602034467837477080655978394210711370678708976604219032274620780240378152184)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [101210103858,301050276284162521898819638,233350430349677100989063224,421300393955117050413429612229775893201556976412089209827341148224,6277865077702519501553105811339193101071453954327002259523,77050191940,2337496788550188630651542085707,296214868243694370434752598,28272990841079769540522477930615901465612016118220545267430558853204582489,421300393709842925491295410012159371860199365009328193016067039433,1897360154491619583272194591903269250526206245953894561042948419978030097227882701,10304702164988673757277914946904307,3451291176551839634302222909911090111931154104277318052058805591908629,2525699947904559663630645043490,2535602251470702789455480922424,233350725623727056544112953,305895130102515090966094139,37783489919225695215933,1257898213499792219662293147967,309522350283243142510420289,99062620482,421287938713895720704147948964864153857017010959441452386946949444,51428270716533559125583051920547396144198987415975253459116357,766335469140306513345130578939797206110953694488207687,24015492190628864643013307981308233,2228539928253725423486414692683,51428221679674157765768193873860363025994233019361894230958413,3451282953449383283092159892800249526982408555377085335320311807385936,3050406366572054293003138376018,265991427082939928335196503,28272923426401551852883156187274432530588951138398593594514237458891448664,51427829324890888611345267420933659422518711765373173038883161,163513705180270131314024237252435714396,231611346997312026169211864971882123965007547711053804833139224028578116313437,3451279661435736203589342094329763786024533486528048390914246047998302,1862055270388235384555915583839,2337458099824367543776212197728,2476109802223759511190119031137,12757365731247549905246084144680862871512883558,307093872184388361979371880,3723878398533872686337485447530,2931723701008756825879321256299,2466271568626570575566047322476,2198811232685460106325825200494,295010370147117773816504688,28272411108421416193001285717285033117880838388895431901987223453816725876,3525783811222792113366019252597,84415795567535306647334745246839349624,2436499348039234091455928377721,15659902110183866619079532621898106,2535573237251032053753551036795,9817686614952871217821885303398780,3451291179967637466990836295968355682605588717398317973520850835775869,22717170368644487329777069427564926,6277853102522497388678584432478367460423465120623465111937,2436495720228649482054496199042,81960117936692303625237572575633154797788912905340679366156676,79549710870303818211924629437121410894005608414666490113204613,80554047147965687134138355744834637520581985285780735635267974,81357516170095182271909336791005218821843086782672132052918663,28272154983991162830916646750218642839113783460073101317825418710847988104,370025925398299683531957385520842111995137248670677900072920653299479635763594,3451190793944233744008379730251303164084493861490474045255264784130443,421287938713895720704147916290443497835455031430190591628362949004,28272154983991162830916646750218642847090125089519883621898874890496450957,177062614943457636344648790455531473345936488914602293563409207203324287781530594351128975,231605493628855605910869170177791969735140975049790241958182023781322823246225,231605493628855605910869170177792058883661303856133969869489031854106723164568,56377825827973983314329,3723877189607782855722345996698,295006385145924310243320219,3451258260233734722905154669732790233516386758940112923385019173970332,24015492194255641885658020816920989,295005647258153567938290078,207399332364454621516127107592487544592062121726931034791732984107922320575902239785427365,3723877189608089100496201884070,5709649635920062369688077963029934654043496871,10304583293723303614053386203898282,3451291176552526201284727683322646070705060642274381874059448409170348,85080896283817785163665322033730822573,2466273990020326920764349260206,31732093114755835896239,2416724952245188803124068262320,162184315222353895374032518914072781233,1829538788661862255573679467768619638989235,299847252377682208361980344,308310915688428876219195833,302264663042668083249226170,2179031998088632935745348805051,51427657673417325735415184678558777274246144699678118529769918,227305210955793597484278207,29856974723800044570495393638949312,275660765694750342608232897,29856945013239101721368796059967938,2337464144601003520923533877699,6277865080991121192999622683528898120726190119732450206152,32026574493789018431946,2337507670653596706383847399883,20690494349474404949123187469951436,127326466650863512229561264236579201984493091068220345469976958995512542826544035434471923,696981374102783361978372254567058719941109,11062476454302542704365713801991008928618717688,36601583168238294180349,1897349295007227537950959493860241562876978852442134461470834623157382008127398399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11363379952579304900947525635027073369662467988576151335480647751300021389604258900930718991758397180768162881223290113096690898422369268581211192292752605659723616423909431206043241086177397600100218021522893351857437573435447528514957523788769238039440770879612875437479406295978394592631792303969574482204455603027982590584574722313211630370959777942962016446740484999927941802375018134900852828324967930211188899305555565891120551309071465182513684054689078835494999417285292412382169792638639344243415651059142153462008693886793590634534316828367135387933966705084324545227368601829615432108782305426129374601860493755052786437897460196119695125927733951967806721046633904180625567080721385045832332741756642041923314756296786876226945054503801486773022661317494583477255577521375948556189466180829283165529082351561425432716275106518292275359033368220729638496790219058060882169609872936095764845314485591179953102716731960588165871604478388032522200997521352141073355937746507300965120067786169109827494397767732713263750692810666441262478853055878288313727081002775121923082048642798005743661977575359051126930568371374978510950912273571085142987256246910089124469117051558731019147437316259688419728444728630659485590738926711852292313003577039575933421114316492325068707475432601584994489928211377269898706825358791381329138025378822963980065286923650299171577353026692340588686536449891205912604733983734997992116421651348633145351490032680316166317644888951343869561331371166333407307812296514526652920887531261636708618216712716626723203514268735255385637785554199854025530050620623974815984547348412410086892996937251237831119009271573555339245287613368092518093057030972792207346605702831001395220742997871231873546052353355044352171770591208806994961588990574778217340739465376226632105012428140099869768840129948145335715961907672788375913645590190640337631538282452493389233601723362388937928623514066657717509342128331002241577735443689744490310487289253103843245465039236116852416648702829309856784814169234485133018448581553641292316459245149399170354275800060650527821955402262672025333127400023131731162885680507770982163947205500016070370310819361463962211961818208862958823672458222423965607441031292221594992009931192167429295277750593002047811082462085137571227068169006330132418311150595983864156514890931810908677883911323791518890836780063625175521363906581092937061768131363695616056176169259434197759844075635848429874529209234565793011701928083074479139548195800418671353230885250343014436114948474910807306000999891995476081953813041759026830406283420189564693958552684567408756185302812721627471502620576072598827516098593801418034441373141069183281224812823237036863039956591368812270050051139303290799539352459686946607177366175353174779640247955741860729439012667481599815689809771415697951775690536013117028115158016716775007264176277769301324159640161417279804646990819957554496568793703917558188042420091943659133676069608086641706147026446119547677994741804251481537859343100881162113245370631759477922643600007301047061163969203448444216188147574175359112686215071031262983997326483443502146785712769870873480517241981010593431554854180844149838995415559584490052891626001256401196395824053595918902407983947174850894759325)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [304675872592813961407406596,1911609144309572045047866597902,2416744297419774144190507033104,83085918386070918423489461105858224660,3644649027684030510063299109397,227305063381841007807865366,85080734143402544896157597950016791063,3525793483219698919139366248985,128285918086631072227387649062010135071,11882682848694705135621887418438049381146974550048499116322243317338039612666792923178794703168054,3793201832398276143051194016311,3451261559077628686128856278959106260570474113995753276311665712079417,36749301304219057398330,5709682307680071542865517786882694772717396546,30992789678531565876379096182628931,51426750331286098718768056188447662316003861468280656818905668,33945143970446965908037,309521760167611957566513734,2337507670653596726175056699982,28272802098412620449780460170752920470884279318493717351788230010662593107,34387865834813333414484,28272802098412620572374109821140285526144968058878492240041134659388875353,2337507665930563710560560652891,1911609144309554032844890481244,2535602251470738844647759028829,2535609508272283487196664767072,372358007833314454061359713,301054999191141112865399394,2535592584786602458078922711651,454574852247034997724979812,1257883702847082958498436784741,3723877190198438989235613901414,10385792185695245847936828789334632,3451264842251964007729323289609521792227641056771887071418130999059049,84415795567515961472821514555293180522,231611346983840272925525523794479062015719946987367803788653965874193453326955,25317301314020339540542859813536077215595407837467634271951062747365382550050075517548,855663428333472713947479658535512727553649076137552310785321730278226058296439544099659557481391844008557,37635591797640520966768,10385831803403871311273408169550450,1328590646377430392433241981156878409376371,1911606724244071301171686974071,2535592580064145890018564514426,2535592580064181927614629716603,3525783811222792113367361430146,301058835699517911549026947,37488252056408374026886,37488252021224001938057,307093724232047617803330186,6277802208284534753209125704729625900267299815688703877771,6277811196886094801189607839469440847475428682266733486735,2179007819572727036320462283408,3451291179766794608661169901954309992875521999891169341322215908745873,6277802208284534753209125704729631944896325831240539480723,696982703330828668123036808334367241249429,6277865077700467816659958072640084528020441214378264797846,1938474340153056685617284850987632383632024,30586943388243852785925835039842969,5040556491926010640608654426259981625010463388,85080409535711157093089782210996249251,696973397598845121971405136895141707555496,2003751407859321850146105161635647743894186,93544713911407777629880110019732475817293319021232,217632033277260507711709876,2436495720376259463442802516661,295011107998866309462500022,6277811192866340877664065956961344557098868318911398716087,210375524880676382836040376,207957673241447123949757113,421299188653444271506108217717953943193734282653415118550324257466,276871759909884330202276539,3525793483662492838916586087101,307103759260823715799409343,299849023751484437014291137,207957674394377424649626306,259947093583189105867465411,251482546468226288100483781,295005647258153567938290376,309521760131525973862294218,166168915966501173867060172761350677195,15416493386690639906378508520956621,93544713911407777629880103973775175922141013254864,3451281305533781302512056136496809231518688412581145319520813102441170,290167877674017455007474388,290175256371651340632728280,15416493386689754300513593473180381,51428270743479264813052909023468743326644774766117433889825502,2198811233276188266647610237663,301050276302181319259103970,3451282951440342919855129045783063395800929560865625139558905344729835,3451282950235139347748405245191301629371948937902937495882606761517806,307103759765284067192120049,299849024255975570974483188,51427633057697834325953482016290170343458804121687725580788470,13203641914912256533103324403858396257085301498,309522645683363088960824060,51426750331286098718768056188204223869859990681988694079447805,2139403409131369572242070610691,37488324114027913454342,51428246151696248201051305150297880566430416466517041677116176,3723878398533872699523302990609,51426750331286098718768062835317867411065268029319970219664151,421297581200373744403814536102840102081331667728200823091336880921,30587349437412885201626820899021594,302259497341767516307956507,166173297392874088971662289904080102173,93547390017166484226027190055080712108589094052641,1366734176108698603591385921946755317801766,2486016949610649302451893347111,51427755753133402653939450515686718578867203076020914057683754,276877220794718876200477483,297423793991242609478181676,3723878398533656513543022617390,766340949771446504231073842773638584951146688145564464,2436495720228595432262971630387,51426750331286098718768058847147042801079427393055131595744052,3723878398533818643129607955253,3733733552221550857218802590518,51428270698572435244237649757878290608111370976753527943373623,766340949771446504231073842773638584951146688145564472,28272842546560144109459765071287539313771313219976955044218069808837862202,3723878398533656460770491015995,2179001770811017834515887465276,6277865077701850479197149892644945818383647432827804623678,169496042457692444766334111734352454464,276871612317904150830621505,32026880723170248696642,3451284598953867059479845466480387189487846288609417161085990793945925,93547479481486130148063358697160929717696779821908,261159413982044247963116374,2535609512109206254528251798359,207399332364454621516127107592487544627988390269461320198999618429209609017752143469421411,766340951912497715703061347772166010147237872476136303,19797890041791246993900453969011568,51426750331286098718768056187879705276301846261135782825632627,3723877190198438969443599295349,309522645737386493280494454,249914985616164462988561894645888852855,93547479220147278348519757407174770221843645506427,93547479220147278348519757407174770221843645506431,2535534551182082527845830927233,6277847101595570240525898033062998121570891279800961639312,279289906697023172663288722,2535609513438290658918225650579,421300393489163558472088365729522297343259753133545405510124348318,295009337021345648611599263,2228539928253491229706305446817,229723652998932800272769954,308304126439840662181487523,1881896165367347580623639192484,3451286241043166055270231082691317880558403933536952542605061234402213,6277802214496808758008287253391043615869689440700588139431,309522645178869769937068968,2535607091896347755037523354537,30830530399284500837738257286865835,10304702164989264791711600574505903,51427755753133767806341331256110038084718199420292212981015479,3451258267666681476882652478316519939263672525193895617773552121717690,766340951198710531819955093917999942016841684780098514,51427755732171083643840806243881136995109786886979546663658451,20771653682734361600920138531382228,766318296362252514343977920707607359037745403146839001,51428221679669773037848749179799520556138901443819311373525980,51428221688655085639377025085650730304535847992224660791272414,6277859087372059070649210966538020794545659892335709037537,2535573237251068093547833959394,51428221631767594346829571416745446166320510046760503638008805,1043058414803873892184565876626057425405889495150247004366488094865612119224029856140085109753,28272923426401551705763582438030297136191951334268414730713344265206146045,1611732153805087359169807229120940501148671]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 103160054644171280142357004486599614469038629907110144278399534983536882972366780188855987717623986894236719634519899811527105120165028700028887262450394947143030941208131768179263500303301398852750334855903018080597700949388480880849946629157222021948165035156331261527478064859136502330697244630615839974401261118665966253487053103291612011078382482864608235528320468660076423157329000993724682437307177091583736781143776499662861491895995751727663164653795492092911563503121030520014435194137578205740744932189877794715018045626373971093994163231874067937765214189230038790986995121681765283621744226558641929501649360866889525137588615175489404921661438476708690560584181798325867407685092480575340281303800276538969106400864498008087900106186664543739905097250622761513589336908621004404706073983145749190958689673108758068422923068368531834172573936145560321960292340594626509410459532989826539146114046432143140198926622907504215411885960732403862411240644346679772817843697462218308314612687680210388123373650095893253830981791316988325272835025525961858774971207097623403823981883567623240849437832843461881135806607555566199372961077498864721351663137340992380926184325121111303968964880389147848101701425927828682979118110734794585519196010501822699247652088381260834435303558686559726713556667349916158410829035992749485880738689468159799365802697880987828051594430217131682998493307895006297969073218703176397343094538450071157451235161482624674008460729848337704109161293811198281068020856769322766038829352547946135009685160988237623737505618466606369788837350398998854572526527900734196141239230121523927810475483433934113182857999580969214291232690213585811906720666539646497824632749543978761240364945523619134024112509056766835718907605874301052996702565339773858945875928810373003843231234873426135298533078057390619139123968565039044696070859820500278109730746135992716472830567673458554126214686184427786259832491592812241976772571415660268807292091530343496263279351451153203660909969898907981319702364016766079421311098942043902320580246634744908395533887736081884776112989500458982104533205189967857469979295621270087773894515727822187824916806713906883732282448988487374137145497037607769759109936400458936957102763635330052951840343200978469027961583969306312457730680000068656358594079785398148407372418254956024094259304226662367088236522980047996697762405435032088441533471358377166957151807114455857507237431771621590430393008775802738402339328259010070155195743335001351348238489610190401002359247582156841757956865704633527860718858265633216041226209638608170535666421193525425046998256911836693893301441071062801602521186236850948816253342502937684004878001317082236956702343672808779408991498273068748982338224183950278496151378243800230124841636485041966664792676785717290160728693091680910931003164005260139475984964659594365458578169880518015173175533970092994063865461705281068504567863863923751884422461635964029366482337734089569404273084273817093926376062527035124977630305656177251825382082819312849158917370243094444784109727946164427080702394693630831950564315982303130180563411444557196078840601767552908259923012857742515612109593515457071154279310600680365851029459423982281738263950145358966735078907692290671436177005699846711414299236049104990499598977146289277693363596812661501395032958873128455049268911514603861473358290290633411434148238747584666773787866857612385947483626310309690800376470442622147928251754371867268615529978986057194899743650354715104517332331390651267755210641744181981063452385641073466886351150830826691666354442109013014344573139738310588659807047576)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [696978715322273208254870365990496103867511,22068053988432650496690255896716520,1481069051069654962329657479877612064777453,6670186929684291449360143080290995255442028638260381394159,1393956766192570116400116813386045592446201,6277823168044891125020601393324731883735227594782356579650,20771415983738971048690463679063363,28272640320630259561059790258952311867564838725512447963163317539400099187,51427804792980478825060097946354110799824137128740939946567148,766318296362252514343977940514647987603724248416560626,51427633117562037606463691693794470876216672740378377371035126,28272842526813285633761228826555936093651597194624786738333684938371245567]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 195169268817249683782040595193014754923998462565305663030295668771969052097044845690014444850100790624286774766014510486879275261912305579275081929576028078115722642740054459836499629197744319208988503734610126502423844436419610265082894637305005865945678242423089600942862108766557223863520984102811667501193481151752597643724281100991865548118435337166734422979237243910416967905592385458182119919969370240561931126473437149224852711891744988162320614759092684175658379325592511379487749754197177884894808361564100661902559529057118188790072045897256860494946285294361832597157879916606376727546572303583351285962346697971838968803057480435746604830924903963283578019411219027920737136423835269950999091218942924372563932535502715180519204740067328588662847970546276477372122064815523259188889804334072144942633435169084017419584099955455329922156130701965587625369659118017463928595608955235376075667601121315325449593142901484274440203605607197472097626712214200048043451005366938044976724778233500712687163461710035070639468646228855178294352975586899748759687052024783572774665068743602645979952016377042854770569655188672537951524853352494977349178310022764693452467852157751535753440053606859937227333836223037716360187735967779453506104301186762256096110223101417851800320888324174083872145405603574151241148239813157207117410899144628075587684691722385133303394658041010691250946432968322364095705452310276150659886822263124271003367946374714348594892474111545067296678360248751503902848649903908141677205346785104716532611536396739339083039591917080911488686013665078626398063170464486390387259341717236749742245995222817952714035157845093694746614769179506417093803881101979303614715439773404383729109315752844703603816767198593055187906521867239877220837467055253914594915319251310554069465726330086104857322182904445609801218673000761371017395996760872560616798386109217711873388824816128173052559413551403116291488845334763258647431733507522572185788888235532428707400378794838962335086665113601883022111549822787084792524292931606048142670790624055614748895898173622544238979035102906717713511178636175562533528355809544792500082881750321420775917255681000930812776257876881269713796981774989945740176277489807255881880624344039443993817915900362483342448163135160594977584447663646284343829264176575464912627023320895798500623273352037752752871922552303448412686310329956278298417643759433087745005935379290356636472312413497428174871229575958556690035686242741871027161158378918891928749083029481977830387922742379656898317052374625566390066201223774620750789557280321311081836385624953812439978277022680103554952339434127201390253139088308129665544084368295949550104298445263276636207956462703805863573480130088810218438814982828354576882870969648521451226697136281101117182564978559483537640559076938732891681721917)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2179031998089119331102979892743,93546141175435366511131264053529278227037671433960,257529684737875211390461796,93544713911407777629880119691729490674272007661422,421300393709842916356776361333124350491481413638439001283714393972,51428123599943464582001663306315262006719714681501692273665915,1897362868368090931693975435150465281593199206976669729430295339600343078581970829,93547390294838889637775838800529820280975630051216,6277859091756028764757154986193678435455965390627363137428,6277739348002853107715544711757936217186472532486519039898,151549273994550634333263431543228344226,421293362693768420708090577647544915057366272476430066261089888164,25317301314020339540542859813536077225096238964894674504696246466748453271004640389029,658865096222845454934085231954108244076465,51428221640747060406590638946188856063131082649648888422901706,421299187353771306273899779576698077751572142321089800562609006550,421300393709842925491295410012159371870121020686663003744247261153,38482705449964738216432097899317554197602071180530980855876626773765807813330253195867218059745788963927732987897,421287938713895720704147938075828168859382961267037652929207379962,97341202129972114404048600547091800979806408192312801968796578035959874946979844955612163274405259263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 943319600235707535125521537519304088380175394036296055173641986435769303023488768719349004559422913319476469417072672708745958687769970290654789341287075923411527318930682309970851468321199859795552640674870398488630991589278405405982434712854906935857146684342549122773145707150532517068359312486761524570005147125345192111906603136001790559188354305878051302552613595939049649531216828244002484495284741340594200987590454949789221016558781407064453317096967340038769570106351753662687983333999738098704951497624253240040932320987335741215963524278459917741878195504966386572026383210192480307227647648367820143733163245498483668980397866993770943695549252839678931815554932975499367844264043458885207067892462593694356105418063211150740261617124487765610407214761275866846643772098567932760272055121971632614199807547877836146280286736509555265000711660507875889005863845556917319927249176380347002676354986837424046616888949122670578758693256743667966339531930345322044601587462089370718763173712516964606310725863147059896170166219637840992739262650352427425203213481376962653124584640396955661817757986899754245300764935887394904564613836285535892267937599398935332302024858877591393141368959859630589291456972604642343006604955973963398267115101816702272393810938616959849450234530562912784851550792049860931506051341146300460173620455237408966787569604119599033803655016069816159408505539385181638774255641905709902903674913864373035356358003964929155067851206583249972224807139764245164725204731157632097662926258108350517831385938461557313757511657420740734497375863098424677399890789744631796019744980859194015938151474052999589217729355390239514421689525836208373069548399622741920576563874103466220772799160685562118941446549853310797746312477624689469691614648964872787387657915813105478444571619910782554793547817737124803018105822360150575721033369215008044629165283989352201841423315156541074626720060477078482310531436625552671026326903830276509579388764254726381553639904775133175275410761257695862461344630764663423349929518337932826003393031060054903352531416189568373221182343189489380768677864440455793125090138657644376095966934277512213817273000903345783085853116401258446200876330078797054516040819554945778948378959648326132921366684458494615189349834411103924970185146315412522360539993525222042991456127290013625573067240908963953590762223543768810164954644825809768484198488696162082903131571347457201117604430578583261963182254368688875391157051107726206095377767810474907577758919502693081642099793861201135957872452445726527328640286253950360520800742320005072242126114453084256755453131004882150447620316068119966387441529926070726684200765112917049850214659616660557576607835636115524965543720986598858024732373942443606381608262445518349450970129130023481908431514066628852675699208565804388288613705845300739112367136181832)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766331084635394520636375967890136384448309079666108734,766331084635394520636375967890136384484434633708317161,6277823156352744211012486183860983499868030066617507686891,170156843362579415598252304838268037612,421294969141405126424426481926205682209658549256254318218018859519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 318835035051522087163632884628129759402856321130270243246144941613591629131594471062057396765298605115466580510013137603723205190794651462418405051607549003219776575373410086252210063424274896308687476496785253625376799609268900600622604364768289912292838235971612571564976081369250148549707905496125315486018546025755070833367047343740105540198744302525246379665782991187937030589837455171187016425461604294091828237550517179813726215948097065036324933781506269266217915644075953705630778134007898257059142049722194414014425688407587245392766662900770726138323017691633802402663798040590855836891360502021390914047334477466313611583597674099896737202881549647167523192157917610711260501222610120274440773014333653785152905158178744988455628379335939230102036494455219257218401034485516394013213708461889992990284611477206744238946595258951929764037359989219307803679485440126712764520441105184763492847746612579128630923564796410085625509391841204304845100335592369404652034138405567985524900164722146066069087467434372868428188755027207688133931584958496142612773366952611262462996458816382868109905177863264583005531070953591788074709371257319928574415560441672327173985516780017689670462887557358535556284791613956485319580795488986817677307723929111491855269655748994631743316071753417894108590786333946371993187265741422584778216050358259850632462076737823069250383371472465786684525386122021652922686601385140091478043462171990505361027419213595274760041429404376199782211230168315485412793816067384788842904892918621259507248188789676141722162343687869889565422881834700139311982822509206274954215540651261696474440146505716629279822573683118446211705306507422484539214801543560677046579214435551335616594207619664374654516134089989345746032759921090293781965248424334514110536126831720238537246382726172385004399659730944283460626817155145859990253701345047630507076419549169271478671278933416367050278407556012102297735569228364607635786879753422663751832197346004970719561771974257033347377535226377296638259511988385999233822120764218897686994678729585274647036578468456241650139927041004337912611706533658311801184889757400817194833286501344216179061271734733321993115712360971105941292485850613474622761070303502383560228027599668621335676106237578826528023261374471359739751255846196936794689965338098321370715774313494259073656225308291051119399831949107345627820019472245246580314671558380088789685794907824871667883606204687912058495394058093158398430408709462277217457837925117791643612235960145037605330691455265925882523437221853287612828090653059315132677202763026453416333935417823091394142469623983533352090158135987174603048209660656703370454631332664924419452584015430531479778862565061546736264766623246932026617925729915908728602554934764968865726333)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11419032459888644730209974220069167471359470485,19960000754931576289883107172821913,85080896155065975120181635654026570652,170161873400161121803011452099569789853,51428270716533559125583051920547396144198987415975253459119007,51428270716522232354078376531148721898998542102251838184401831,2047298245255517245697725011632884347087785,1050918240965681744897013840502093860973486,37488324114002411826098,236623192436021264718125644604373085111,51426750331286098718768056188204223869858514942462797315025850,11419032459888644730209973629611227526068480955,51426750331286098718768056187798258734909178510125883292101618,51428270575842834535718559087598630967894283038419562558368756,51427534977983218909066547081025598819486146043640914429324279,127329380980299513549027087746865467740546961738929054939289113928660580446711295491943423]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13126360261193226054894930987744836188122545935903211322340916954667339898070360822768990603335319206290857370903175198390042512447460698867673520353186024988994710146208580296121369052117014938945274928412866621597291650477840195620712912561788667927717743508565460430429385134890947464969121932816310826530283965739575606765689847887387215419895359099593598347782027377281219954543656674341207277685054593213947319219324724624691553911372103358693852133176403950595674280312788274765790986117600658753391210755730836728695748830013963187608976717828427728502000212468788354452481508676475461466896759122476315994414224198253130372413171416331505711389378868197371773007387091224859669770839312399554583899269334948560290100710720327247012954907343689782183165728702581894895376381630403012326263550207099409371417930233425728284499151569735502543195924224939497287193478154303295067439847440016119425254903054147728450587656882658253272103524861588165410903313107179787206709835136966773340676043811052761664302000372878309604086417340000038056049470976638512933636402661500933653057947089010203748929766554829970875857978999055208119438830095024638144404991558716092123472828240258346182436537323283069248234819916102987648380123993882079563534218718511894128072885187099224599202955403714116537874847947302479068053328111830530900287845963619193617931212904958227019943935399046753730342725822270155482024134995684189165992281705748918441315110359858497658159707398136549109598656518123586067281534241942870242782952305662450254251820698756358938277895457694222002863493298669641556308854169354469615151402966186366652135934554378798579737856079131214416169357106000895828342896699313999605681517972585404262944644947149281809933055203713259653073039372573084601549199158122402606503097884377922544645529289793947543517523180732823925059462045466977863364351204941704513890934359847850888973471159218981090065221818021105522750326916613998040876009098793517483365935829599695716259605158040046232514055970369677668095626811938528219299524675937286545056007856185011420966815991704077030302903597530808041169502946396950401162859658196949027744582227565554904438862696104329544838832798894026725142656248432335835823113851922079198552120981229110606534010840537869187430869546389967436607932369645251584742259118717011039501155181488948200261658702288694296347204997829429560927989658718686156329191132170495741641473971637808730592382360894248945408757208379121424151473557536129209495467280603617660178026162318760863018894181375715112455982488383176422538995210134941605359846806416584823567392495732055207614252662850272449199776933969062164800552365543443126603143805013465831165343475938360861673755868444393284204995831242345762888893256188166199443741271825917163313727439580381082449113741425687243340143585560269348220522112964132734518166493)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11419359132954893093997459723286383339605634067,308304126439840664328678515,11419359132954893093997459723286383339605634164,3733694863053422219545805073525,766318296362252514344059089963730000364552047557913905,11419032459888644730209973629611227526068481330,93547479525042273113943482020472879468963110890806,11419032459888644730209973629575172340770450743,11419032459888644730209973629574950238615219516,51428270716522232354078376531148721906253572777490903622528326,11419359132954893093997459723286383339605634375,170159439540721662543361667856212471115,766335834515715846070860129869470227894984937980603792,6277823156352744211012486183870889439509691927743488634263,3486193910990737360387721440751,3723874771756197669655498501616,766318296362252514343977811750743077645367194848374257,766335834515715846070860129861005385217664837722877429,56375537992777484185079,41524357310177775337454913779843000592204400670073264105858624158216531455]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1891404304702057264703605002153418500322470006933615097618288138406801034228882701048044484823515492454236195864531749142715030622344925922823727547373169164843212633502816490657976386072423102017045974719791640308945160471881044849384546035193835816405887945915313118333812385094008745005876984369067488886024061282646570952425135658801334477528563068170410479094624417766699587471406529910791128347380090476262943672791775979915043950152374317374885304148468829995262739783105071724287405151074577153055174887110042325469124762837362443664802113318595110122120943479616932364380667784475745856844936565339188298952242136031648248668000074904588873674587730037165253671121706696832306526943729266163437409885699981524379885576366658661088968637919086589915175258737342726168350762105214478424364834028497044737597367217528868862462991556216148606184955800735235244246212299864726118077802075987919216295384780971705130555429454939403490587801867883821448816152931665545578762706456617848456389453179746069972399660803398256009552608011871784720166317202817224324001441294846348824400482762239784172190125589491082881467570224550985715425560070685550598921687186602283532379899999735260450823604964039083340090800790414457686005193867087197633552181153281606402198219488566223048515196257381731302336181231866810734325243701091401401098645240004714377303542427701164910643742200325458229303673110753634290594175822583664185062690671042075515660647866414700234732702902389479012518385684596297378087300194976001104753881322279499761350247957823872566101765359149639302425375391685046186357757340834389048143079598753594471032679561315069409674789098401895768881906281494600868577866420538547974682473361689336513226895492631428885483878480910174693784721176757217366818328283996256719779373177064180961037190712337048322592037583687257644183853828448599460910722050864258781201892205063219447607702997487965014444156837189123581721794591879518336707964041436251405204855141001395424118711325417962085753424693743563549597961226843873132833670019496187689715167813480928062901801639327852454746837913717308717421320852201853154893861311166968913110627143022409771821984020348231740178257601958965833727890699090379900722108123937536338078414231071278968870726525536785758697423138887587240478546581579893624646592092947307232284286424329153260932895627131680946576267258026265777452535664327657750319520449036919400665499318580396962302713597982882758959120713981950625531330931891684825886145002718851754770219644188291093966523592151128312428142644951848477153206883785429050635569457974039824079762752993328415321002608202867156987060317954162083659846954833875547996109997090852441071144409564650900931234148619618164184883096656909250594047704714267055986427345856334023677140574955292866856252319663809513712449789155649351995807721853176757305030565263232074295921012753869864353164493690760426383990862463056785035178114046510832)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [766340951867732887775873788164072818361865837047230028,93547479220147278348519756197068358986497059499601,766334374619813840553521245516084096443148395391266386,766318296362252514343977940509811841603515714828021331,6277808190575977942566603778108489445386786451794265681492,6277808190575977942566603778167912985714545882779440426581,6277808190575977942566603778167912985714419744606478708310,93546587190339337123594094768780174909805849521751,6277679483799572597505866883027997201822067410010939633240,6277808190575977942566603778167910567272484704989423644249,766318296362252514343977940509811841711654882443046490,766318296362252514343977900899357804796216539243392603,766331450010803853362105518806508417518791688386293340,766335836478393763061827059835458240937795634412695133,93546854799281719491071793197251872737554244873822,766318296362252514343977900904193507930533479587294815,766335834515715846070860129871888374682119375682842208,93544713911407777629880114855435718220624719818337,93546587190339337123594094767747157241678114631266,766318296362252514343977900899357804652066166795447907,93544713911407777629880114856468934073524338077284,766335836478263094632929419465488305088541835419496037,766335836478426430169051469927950724900109084160994918,766334374887553451364786363584482651564182532456230503,766340949771446504231073842770011807492302800621448808,93545249145627425286205602624207878288650750176874,93544713911407777629880103973479739953711276142187,93544713911407777629880112438026999033907283013228,93544713911407777629880107601880908645629007539821,766333642263259849716482824342220858322550274728963694,11419359132954893093997459723286383339605634671,93544713911407777629880103973479812028897500114544,766331450010803853362105518806508417626930856001318514,766318296362252514344059089955266338981559342116154995,6277802214130541302532737377544359185322634094266883026548,6277760304474964610893380698229017421369833195659263782517,6277760300090325883539780079843119160148766911023721786998,6277811196886094801189607839469440846737360661978700623481,766334738389487847893671477105844952614765878695997050,93546854973508285358855149050425396061041950240379,6277775275366986609997423317674601350614945041204267757181,766329989044400742106843640620325248494271271527558782,6277805210574273240216445424649187461438867008313539997311,6277760300090325883539780079744080329785593655589629898368,766333642263259849716482824345847192861371412549774977,6277787242873143894095969028547856466930808464364432305794,6277823172064020627680584418384868800482464850475834715779,51428246187627267203700509095651803911663357362090225880575620,6277760300090325883539780079744074285156603664436766748293,51427804819928012014024708820382036914120731669846082213686918,93546854799281719491071794407063136067721478057608,766318296362252514344059089970983555228143850519572105,93547033205243307736056925482702906019266939891339,93544713911407777629890025630338134803498579308172,93547256212695293042288340839885632502881999695501,6277865075875196439985506551121755135704235977180380966542,6277775270251730879339263103961704436107954485602643390095,766334007638669182442212375263428594473262647799492241,51428148119887465809096250398233928233308996262605754576711316,93544713911407777629880112437584079008958556450453,6277811196886094801189607839469440846737360756536700612246,766334007638669182442212375254965523440149884870897303,93546319581396954756116396340603624987236806995608,766335834515715846070860139782661210721066034113326745,51427804804962966399988341962986622617164099807917790473793178,766318296362252514343977831571088236916125322307743387,6277808203729626493905621905795734537416667903957887397532,766334374619884619285840800716484478361494203179249309,766333277378483246241348352628127423693874956630011550,766340949771446504231073842770011807492302800621448863,93546854799281719491071793196956724832374892048032,93546854799281719491071793196956724832374892048033,766335834515715846070860129863424860728986062074195618,2535573237251068093547833896612,11419032459888644730209973629575027205235584798,6277862067372336508971780438855101420868046755774554484528,9612578350607217172137896532098489939930201810955744358193,9735177993876488280806564294270514674619700940730432532274,9833257708491905167741498504008134462371300244550183071540,9710658065222634059072830741836109728272168991524331499317,9833257708491905167741498504008134462961668121299019673398,421287938713895720704147916290441793786192251501679334590433603384,9612578350607217172137896532098489942734449214517601939257,3451190793944233744008379730251311804877832160141918238009636309217083,377257187873428159066183266245366293424299476108962808128195727949522094665533,104451102091488368401791950504823331000201303239447303562661344028103604483956224436695618273743253310,3451190793944233744008379730251313133294303772689613073907312519065408,3451278015730311638811489153563109008051897484504852443559016514498383,6277862084545114562970781591503453064271919028200279420758,6277862067372336508971780438855101420867560186694085652311,766325238628845197024703153145968192129754530309255000,10304583307029900516083010196451162,421287938713895720704147916290442280752225901152759892899173543772,85080896432399606900838214405924564832,28272802100058124958037856354196180437508564643793718193301501806707519330,85080409486185091712195228154347532132,766340584396037171505344291836711713137577675550142309,6277823160737382938366086802306311347226617564481872768870,3783299521305050683868794793831,6277802213399790483867285918442516768521554538494610943848,6277832135818803972080015708539188564286200663283992932201,6277790239317188058547339425746765617560114286771616132970,6277790239317188058547339425746765617560114255985290555243,6277790239317188058547339425746765617560222395152905580396,6277790239317188058547339425746765617560114295567709155182,34683500108955326230383,34683752310534458978160,34093276356190658506609,34093528557769791254387,32322316867520503623540,93547390322061478991450915877599788875517086969717,301058836402119036642307958,162181475387869920951323484027938778999,3763492480381408760679576809336,28884667045412752040769228589117305,6277808190575977942566603778187727280193249617726265405306,84415876746694950045612314105944190843,249914336579042632531460572692985196412,1897312203807585123621840242096472912464177161655692393201884200812799627663028095,766340951421717983805261325333356534249341164367163267,421295572356178920088990556514089321749988649515418532774287814534,421292961008297213268230135624488610057544710121854157871117545352,421295572356178920088990556514089565198331060145407851661687566218,3451251683438299296176116103192129981978611730772687315879708589338510,51427363338482641929514410946158607541148469358042482038058899,421292157294075797234550147306106915181717626137020196246514872286,421293161851032816988160356636016600317988724954989744086475648992,6277679483799572597505866233911648421613552056088590069742,34387865828215995052015,309521759789248006552530929,3451282947422114984013021859528669720567236808237748889476288526725118,163512650494975578016046467045114064895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 40957334492731387333215144270161257618901300852020684832953374012409583041195507456828067461648537243969521287415260438819449780893503324603758739601306099386234903650369585614143336759192038913650767173757335012177466358542868044266067685657285230550468193129764710214110824557077833567005252461684399218435215624341743464156457065211135106158009478751682829234423847428300400063448190138320055479477370976336888885998151443447580709955889854112509789742713968534637113542633292795903337560305612843168084931775923520418520374559422994190626555514535090985170335185090414503270727153196625643322249821524206085901935399117449985809143906876580617280935032888817620766063828921227460432244708394625154353418873794613211604136498018079699817943530093299677686930592677874664013514252853384766859886112401554528406414802599522015332739575847296555538701385736354825107869800016079495507640701130471287227286598248291373109916736450964047871797414686396976561132146439664749715485840743246286873381779215829594249474606426233158697916759324855008870980760944663341422839065504912692511574935066059749407772234839109465651021822170956327097814270591405580886072588711663688986074909886598642601440948538499951951189219061339182718211091865337308502122195660251358192483307914729152808013254832458763690781888076251804454133652991537885079562707404772400295263627942745448595358013665146922528779312089766435431356305048146427434775138093639795698501502611842499675361185968003867121795507037981021335400416407820579029776922139973043509974522028583324170683262403549683297110181648917989465876208067785467089234739814680562159316299487615482751250499339787088728315344548317176347319250823621711053311633281996709344654191051377730713446528053053430708761649765357686515007193722642447108725706135280640457304754780232281714441394331847455881529439111121044763444806814564571833402269556459903718096431296203244654532971497508045577334178659240326932207800979929094644132670034571778843774570729796450562199411870177796857216909210892548915944014592858510043639113103973698005867418937566765766252257357523409079223786235596618487235212544677605159926757253219384873143071086112227658282867735800113654397496347853586913482922399516343778154481723769481976799479200743365243076956933890819733075280332723826561664689699541567138956636141088314363019274480839553178432780518501639236819097715799580383853851724849202490445737717944366080619942952467464784408344722693962053930637310880244687726280262709497514536171343832311098768813668366186716622928177741244141507249576265527821908644096931878843716718230285902633701182883496699281826891067366089944414641405019062219850528934082399744646991428056403676124096894040506786771159008937991106448355485551854850603459203371441795039637687635466689437208251186614104504451686857226192565487402338060207600149216106180632701235851741438954592065446706055746521757985279212636008056312796692529378527270820082610154171917838994232864146241500151548514727290563966308024233834334334531208271061237438893792571032230969985910010909985927685221700637535732069397703547868533625123611003262968279002882786527592415646992052442496253955036878350049551746501397066368563197943640234045867619891854234871221047872074744326702670779838822980086788123151409885456861099631996209099536934069428235252192815026181174408970226252212934617002904467131912193224280368332668395003911047636613079924512)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [84415876746694950044855696171990298693,93544713911407777629880119692172212532041036902473,20771415959560749822341662607585361,169494663283552374656847737047082414249,766318296362252514343977811756793020216498050232004874,2476144861367694263810945626379,766333278002904111800205800591127535219907503368483084,3783299521305122719464814522638,6277739348002853107715544711718314882374783036452655902991,766318296362252514343977940509811398881693130170872081,1524632498217169290331974388503337180475667,766331816322898932928142019744478224799818610872987926,51428074545120380107289749956723382313756076068322213012746525,153191099595787877521190442544484073021113862524053958651747438077452022035853076986999073,6277805197420624688877427296971855561720229394540085424418,766333278002964003490788148623258343238900792018907427,1862087911828140880508190339364,766318296362252514343977940509811841603544302130344231,93547479481486130148063358697160929717696779825454,766318296362252514343977811756793020216517841441304879,766335836478333873365248974665888687006887643207479601,93547211872543747780585660268541657937358708060466,6277802214497031874352623978585629841995884383852238778675,6277847115115664762194405700495698688385339711602795262261,766328161632119858830539560515633625128273546820497718,276875449727126210991501624,6277847115115664653302054281532527818851377274527801454909,3451258266662173472910296805716538985229419434719824252596113902973248,307104351141971531410649411,37488324131624394469700,6277823172431001843117428046810321856366353108419493540166,6277865078067850309395434479643830026674370365058557718861,309522645683349901532934478,6277808190575977942566603778167910566239160580979989590351,766340951867890780788129366473679159608222241172795739,302259497341767511475597660,766333278315266993074019367866820436949199294056149342,766338759124769389405241736693905557241958629519962465,766338759124834723619690556878890525166585529016562028,10214961017167940884230437153917990902329749874,766338759124660497053822773523036023279521554526155149,421290951796294478948737627018316129942475422166341093029294944658,766336930641943844248048792546287666538829629931958700,766338759615276891421496482636821825277695347704246757,297423793991242603572081126,93545605957550601776175867197618900239668615623149,28042438110187193479662,302259497341767518455673327,6277820163197390957323309702803577779600568498178816782832,93545204544137028224959319552771441113503167197682,51427633090623639427180489105382873822981167103315227125789177,127330231016536296394599683289122921704180498101510716096196979609642741416836637933220349,15543241090885778368481401629749308821359911875924421537129155506566102591104917746175]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2695022317894238194493055432308229286295389080509853520063942603163147641116122639886643215413847431215797334984343896791418304204054833341973138631735148053669958643677985269204444191067934330448220939476749891923216732052071979913716685199127259784399059888150641571262563712387001219540462655165787031627677658145362951108655989298902998371969547692543056413411686704249769441630770632981490796141760857215461949092783677512046692337774993820109502117542234589647187565731282229087066716418761538560079099291825405116478215660958547636656604959998188454477774281574099050430428396028256250178966346100152345255830019511235065704962545997987649593420096377434313667998910835615878479946349876108265128346010072024107140690271189425264654208101552575116518034960910288726571737860536194704945612455775781084631900215025763098308363329196538979892701753694203936806289995141102816595599009325007338996947723750161472147286274383288368234721526371066289365022655512788956076876995102363978738344081438868760409860327666565946201645019212696846499049599824329075396282591771565743794027308752894886669222140863322441382199657390730411627846630256593569772222765311455209755671229247310940567165601188279455638426914105366239893205196569492407425381607463166434121417211501932973537086585817482599262533452166629752802485897883416408490039090536021607119946187282290676497529716085261201137906927683870333593443186118077270676597847385725026703054003760041266693920123906771022605375067631886835467827673235482152833381579250429935482893251570887562950752480780191152394894377140954289950754775850564084733321461934839296817233421801796893517116810296619137004800467821100271887971232324744377336074620711085087453200496315498459861442678942033711687954992430318690206589980014876509457209279398005188789367444315055366607919431469941610459679189527724959575627399112243756621264184672782595417337225224665154580367046300482870656246029451831542380265151334817242250732873293538689572867769998805679472126350076748462414783480094738854244944989752510610617890054713288764603251446334685692885117331519790722692911478272871098630642983880449496775377170578733267844240014082806761944549447961155512734537345056216007971579119268084161175539845366667615399600882693276342155361621921656598199345573633676489316337248109670944792354401758936053494503706099601475013985700232173584830485461588396466560605583412593379731767098835939019532030195952612622694197269636364100820190583839045108116177446679286841689995867092379715727666124960620555347776542219192054318548187475013981286755813697613717082695366250761362650664185155409568678824963272796053026046857765599380700819410236660598549607274463178326283476596277606468279626898483254899690837200899973134704356514469450755734940519560447575007638726875424706279458567484091241560775688903443140510498933531760192695657632897686775812223497759246772053584505040199706098620648848204943212570014279667173358894561325950187218750600227244230573811736143099410960607710707188344173806279215932434125733881)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15543241090885115585142663371076669491208082770230590824022404384374454419455229604362,51427412438204152918468088091741312735318046823138775363007052,6277775273174734154001068940369074101540520522715485221455,93546319581396954756116396338685073531578466218626,766331450010803853362105518808926711879832536276578954,6277775275732362019330149047225522558794015793919227638414,766340951867907114341741571519925401589378966046946190,93546810197791322429825510124486963610184494396328,23204334446100956482164211436696490,421296175227739569691187346163543327452996877091474728012960019372,766318296362252514343977811756793020342636223193723821,6277862067372336508971780438726342354022982435440642274222,11330019991356033460312543572926672032076805040,43292821978331779108967906871185779618783578201882042962742976632926811058,93546854799281719491071793197842168547912950526899,257532193476997654453531572,766339122894399840602426088167596656381490631309308855,6277862067372336508971780438855101420867560364815775216599,766340584396037171505344291836711713137401752884032472,22068380863841272622072378266530780,3451291177556838033855230440095309612204304332383824902953946687255520,93544713911407777629880112437584078918798602974177,18700085455062482465240948977035774203573164268031088857067807581679671894890550801387,15543233681998999318187871223630055614990977160643794927922842132212862218139113141247]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 23964571126228463211697044168433555586006694314719385692809551813936693280341838021675976707744493955634240124552904717358021384631770065441724818420600613553770260941488386536993224231535994606501121853140422006917263744532168693392115042792000837142572551098911457844739576267498542287784748258040674693904244515087715907793825511848428759753246617409777833101054032568597365449335103805819728277836117276170189871515326935304279859889680111179678522211461064866693387142350206255857305905029309726897986570403679136829403103613193760171395906498188546695164918841807267507004038762780588124809550039428102854245870696413824595366335928593997957233824574312901429752275372732067701897396567572460096810511451172987555250775170957296552209740462017390229327109845080182963550214416121130140991389102870177553497601914428561989096661624175805339520542889494745417720263497386887865312176260065301937902552044800147916198491442393745347620042603998693129945694017649128140601109103374901685486634128457382248571703310776438967536428080507412351894551928412261330026805347699685067021484990530670859984002034046656999554222936482591951209226896022634939884817847373757238340127319133636485066838943176244670177210432074697015504682766295108550393190373064893287258875292945466758641126681931632578589313868097364667305721777012723939086094646730637290809544115869791897416152715899290024586997845520798306279701713664675988587687049717211843234202561691925170927536741581036521818999766548903066763960813090100403710415506142467662308619720534187296424670402950512886093857749741655200917884040941414020004166228750667504979247186284586626385077326572447751975543962827737245284383530340338204924828181022426193644041891223839393213185570482432565338004930045212098741294443224742148470966680499746467989409945703269753645407569615934538605959342011933585890870932658446822794380594969360874287118792526562154749379447706482573045977751056060097747764132644247178068235457468237402815481345047100954127222860015506352441935550432543903236080934921794287724309840156213151525872185522992833106443773160387778040702145849218268057473645193184770234752196297183949603483862999362506943387394939171662998497748623544784840429191042106087648175071139335257866574451137423619242401747251355135128489692563766881739870438824098796030565244103407770991656484420916316728262015760126905258298340028730015648639767755805824553413658086864366497058539463687162043590796864983765933262448826075701023980003493036957588764782345435628859288792195268693490424000652803894390635817323465909612279710578976543966696154615968005273538618677435615085214678326466915784869307654527470994168343988084064742077666406555515123961581962145565720307913928048928577143677012398198290717195618467565075921980484241798625904653570231328475507179552757213525841036080)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451291176753197297387870633991521463828200977553344671302314774803459,6277862074679978510987186893618661206053854718463210468409,51428246178641954022336523145083022381544246238157197219771454,6277862088929619474963490346104601623221629921029474530367,20771653682734361600920138531386439,93546854799281719491071793195923508997067459834956,3763492480381408793662777603150,766333278136817475342808502611211378818261135677240406,51427927380658434325156025314646470143087796904716269025277019,766318296362252514343977811750747652852151673915454556,10304702135972683361238519361877090,766318296362252514343977811750747651410993193134339175,2109704938332592719011907384424,10304702164989707567612562447840362,231612008917850187413890496831543212471677559150978405690763228880624390452392,28272977338065956266823220677914288767984737097702258498461339304074720553,6277865077700467816659958072640076065539685897575532377476,19554273312933297342194661053576625,6277679483799572597505866233872034337256808407966711494136,85080896432389933723465926091082085882,51428270683597523468287795589774901120988997289172111989880319]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 48138689451098793298927620988422996551981399330506369235477770771709382118937204524956960026809357027568902511511961315835956209952432842387713313373209592145627237297950502603537530813417842434943971533009647354827589333923951204040545912937381520648326877213964080268696391149993130129145005618425243802158043220798034897874090366559618623049753800611805993614539019214076355824231015636930485290205427979319000949621240030694276184040133046807457924540407414986236615017839226646959517626502862563600229189376899578607281361211844606727497916236267672845926729041779399836856389144864794648648379056614864763850840005419291865563034838665520526206044412674870014222271702008027235154358419412575307023108636915589353035508703603315959292773167636327775621910788815975691705507185200871442426542332574435212361185055890396694202001114757207500524802588120400319539631762926798121897731728095866756125194750947923870230792024300410290794800163348356698531619845499203975544848482970870295022361526197774652048053404823290672230680526122616490660614754774910200264374821659187753168973032049907261048716975634697025586335342679743290976958433689622055351878768298891064777604766814147660609391905357536284662164377622326492348100426584513007514861859472284390049135891858000681035980965407549686724847435475013636582634467868014685921554731630459994479859813230883148795652232002358780502995960621315901483699572766274211832656760241748129701884174141945391748447185956102247001075861886209643756625620405815757374361739973928933078765415395573158685382154603491906260073293752542598292813307807517557664974701653156689640008183469509328532260911903613286578170638026603614871540820774555460061662031213501530413946450788607030108572461880131711171177295496596882136650418118464114452649452721019768733394730786922423149035009800800485921762117008203425067225917938519966475356765219612958812212491245398280464135674899548802352632936669325402257452302673946901341388502583146132297286500454637272972288163557488990798366121435972596403238532251201933550461147315011442976790265793257766520241940134713279956111960932016545872468397825988996323992887486396045761671674015379397064843147092229539385906286677543175527611273780365447020567561891215235814387121222580622553446431692170023038848693705641561002591531471046343808544894230698091618337148318450035516888080728930772459866074941156165623292641844059206428254025275911085394013667204916028099846983592094479832124695735216660493313427580406526245288757296260830674481537138887030974461771915393591685027768441883639048925630397265700482083968780068818689993373612506840745840831659159177227047142114568448281258470466317908611660265082603339438162895068065008072174692031015860317749385598802150275366730513221509341343042402071162428700296624659725129800050004821822303958810370527670725088602847292838443355408584086587126564207970490518392)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51428123564025600342957393188460284787787055607411678488344093,93547211611204895981042057767415871280691602044531,766325604004254529750432704067177109664890479998973556,51427853865776745194073483550067832489827567484304702200657527,766334374619748504345068162468537874430372426775049848,93544713911407777629880114855435718148056952387193,93546141175435366511131264052938784159339314984574,275661652219459536560633471,36602447773617727256197,28272734695254943556603302949378646810690587002784876932312445968375395974,766329988509166522459187315121674520427932353440298631,766334374129132109977394453354752072432108473643480716,37488324131594597611149,6277811196886094801189607839469440846737360661978700625550,51427436958132806772689821825293816474579771852723108669863567,12489789425395050915569909139080707196960159379,93544713911407777629880112437584079011157579708056,93547211611204895981042057769334530921697046214298,93544713911407777629890025629304918950598961051294,93547434618656881287273473124598597795092987426600,11419370021990634564028290551273821156188403520,304685908990675565065713473,11419032459888644730209973629575130559328597826,6277679483799572597505867207526730514942147592454917109578,6277772272711738898296486004330220264708648883641069647691,766318296362252514343977930606290346134199526527121228,93544713911407777629880111228658259372339149190992,93544713911407777629880103973479794018897037145937,6277769279556385644607309523183682866484093782653899421522,51427118139196103387297073610634293205868434017262900247574355,6277739354579744291065499707518704505193056828844544407380,93547345415676087164780906981725507021326250882901,301051014280030657893316438,3451287885744254294476363303605292483994231873310237740761441933506397,1911609144309572045043571144542,6277760300090325883539780079744076703008224868301490403167,31879811277094540982113,766329989401212665283333610884896740856656050739525474,93544713911407777629880103973479956080313901561699,10385792173606578578142231270143845,628634167647031994201916995793095691181948260586307626545074976615,93546988603752910674810642412151804438081986410345,6277715402760027078202132862546009612393677313875524237163,766318296362252514343977811750743962404465220802361198,766318296362252514343977811750743963017060323241015151,470665730144196214155039954267590042376716900200763467642612168560,766318296362252514343977811750731713370052719024846706,766318296362252514343977811750732156145971273621026675,766318296362252514343977811750739534843600761736705908,766318296362252514343977811750739534843600761736968053,3451190793944233744008379730251313134187036817676146985013662454691702,76737569292850585229726195775524376364982589930573177883506552,3451190793944233744008379730251313134430425732918638756441331325515641,3451190793944233744008379730251313133456632327008196528661533446322042,28272154983991162830916646750218762639113219146809026473196781294733277051,231605493628855605910869170177791791312847828738504337368356807935916931331964,4745371901357226499582098803231745442139003462102039699522188231620477,421287938713895720704147916290443497736418619952178575165969708926,3451190793944233744008379730251313799206722545310119973947901486610303,3855693661341255386358087305360097629827649980079030388295217631934336,4071373234678460504715423426056254673837236221295274752291760224384897,3451190793944233744008379730251313134430425741387613017873658952857474,3451190793944233744008379730251313134430188033925314401712698741798787,447628666341699329564870385711787135495167796899733584117011888004,4745371901357226499582098803231745442139142111385554074282250799691653,1897360149300845736097930445634150329449592690663722852557773314866048768041072518,28272154983991162830916646750218762639113056600291422519397513201040242567,1556434751968523683760633345684361288132853085137879842818274602948471826671453372906616960921,1629771031055983641586150322760587782855746540180417979792862904138852959447274882871574607772,51427804804953100238074854652278657330518081771555827251197853,766318296362252514343977881088688775277566825751426986,766334374619884619285840800716484478361494203179251628,28272775135167712227617410496928232941396535576959082351073156294180648877,284125610047548080835246012,6277679483799572597505867207526730506086629559969623881661,421299187353771306273899779582015801140049172853064911049700194268,12550154333091519414530370894503201924553320825597591806983788237989681023921112942187120539514859,618761140303104757948987180705727848849917317058121159245181532159]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 19648011571767613611445220241170965009732830773234138594370099291023357404581555573023772248625299744247779913850870079201503747547678120940831118642584392444574531588672007139811557671318079662584115272067910087319614956004433582350301687725093018826327154847562085221804129644804357294756183984547444973052191150555588990514841159358577789441096697930583664392562717220443767319688866250708123158391694746244546925439703717929553449650067466577835558233144048456458901778348595300856140281896427318730416278951537946359857827763394897323311510441469096993558388366636149084894690380259886155257793398647215074337335468531900256096633177480856318029157855712586853862222827924068826530510823611400421953141097345891399118081622763320712038245628033368852355461565755649289500489433990273775203320141476062828749800867545634303221790022364663901662298156281582823199730056494393382750004818370036740991596245126444848826113176432905895798745759909437340566627680788469835089765661285460089029697468348485855838633749472043328694312889015405838293489361372040811058687385477215493508327371328237494052645075855086039814073821010278847741446071168403561537368361050363512974067612791431416855408387263200234253812919281148059952522140509599963434183791949982750533061931179884404473555163858190668007025046936498567662691739006664930562802600376394080476471110436061209283387838342765998721785696133553559116109223767927269443614979914080722565816270322130032503669716958248767353268475670844505077334298289783442341815188518311028504943415173536141425252598089638362928956589716720480354006741668521280598334419785254213457598095382983581475848080743785768689239187061910537994902339895610005383463550383120328643155803820774936102497166112741458234783009994489093364574123845911135673485591986452355841906756718640862844259912919887524462344507662698050053637721765316605703346578613366248624257792285468936562238810809710086375482084512011021509859505097061357096206522160738084699898674117594879909152941702900254454925633075093120008990932323089067457244928219325708324413848688914510304733801656077915226932181428503051523077425463463723076361017950706314554839307708745101150827294317946958759630134321087233802934794862105944819823951033286720149878616343231216002211845649997455247994064091538937744098611952072253410171414374919189005301671939566492957702611686712712067103213954306226017610933134337638203978697776840326848073080956553909087255805258527785942290027539233131752077744311767506313748550654069256750785238545070311106382954340203294453691663424044677677393692057480835595442257429107603743222387248182329670983819158284286456361139840816398069605491740414836867711712423682346815980078254655798652507479126954019394585049123195035322833866115182040278684267919047936107818277257337220273065570068534557977008520813195080227553509223758674478691033022890319332715744858080228345593786074840305311795349592268458704290675802527969175991122621320921856017292017868466642967024702357068679333786688047882730549570459680120014342652977818342451644809905629913895579401623354806248011450522395009252387347156922106948753095676259189913675947887616981682894729301775678959675702959326350)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421296174344938320667133138400433962079684380259014204202769758307,421296174344938320667133138400433962079684380554162109382122584164,6277679483799572597505867207526730515974228511860158937190,152371715778987684490317185080428818621479613249640,3451190793944233744008379730251313134430346513225689679856969822025857,231609359078617103427237359197802666366751389603030760467913479330813130881158,10170087257672483630884541488767325159065696394,51427118139196103387297073611202230385331623638266617932331150,51427510458054565054844814013304215864257419058048300058196116,231605493628855605910869170177791791312847828738504337368356015295781149391059,93544713911407777629880112437584078918798602975582,11419032459888644730209973629575126161282087324,49017005362841682344099447237160009788503018655769544507046308,51426750331286098718768056187798258725236001065784371653687725,264782796933714012697180592,8544942326663953875150098326338212913900548113460755797151147192067010442568438044597792001014199,766338759124660497053822773523036023279519355502901689,51426750331286098718768056187798278546786544453315186696436223]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1474292875667804114301006006307935647281880876780022805741980220106916895451789493983901702331278454313280559137382976066411326678948381942348997271243464470942115475784284543401533930276863251531421533870419497971040617989771591043366536926401327429338193503987717086907938549756045339457029235469923868681462246812562376410278624104848337604443492914806543722989940407482383012810954390545394680434532696690353259581510371685189724631348567728826902512752011016144915900694666706904352115926233709914846258876835957866814541353292024009970037209517176005697961179585183258586049014498911109261175401126964804781499325620173228505819670297690863790415633308266670062714012264076302117090426180734025692901016194232182300052273078911653860931115525696090902837577424993595990361510116251179801383693077381209482872017209633376313955097540664603998350567602959736045696583526729270835338292629317757569012788235200702502854740567937586337709254957853260743771935382899971250066696172244687248833385983515356426902537075201865054686472890211010084990160670397816684556968626844610582838410314069873458186043462930625768497192032751628342067730031082589013366329208041217796831782223045917396379030176181063220995475733417603106393366736456224114256153050106021840359300984731220692276052085227516553988910740205158319789517643289067458432001236556522104671498181578369029667447731266798178882039144061584635137767001155331835627219195467532231873099096319027457259571973980790576926885618655090592773140734453395134345534292453363086789738000943928508325907474984738459043063265406846016968189043936905463474847076434841146478500879434050782444421853511409605107104938952526784757276021463346043694924275483479874123583615101885432298929349617103633563151833631009572132154190822137900787016329181322289220980942301041423113701568040314873554775119555334276387722960807350287879418035317294417215174945162125063302387821035192992049798954068695378753580029712388102267838185503217487498353760505641742429820558453631141902143830991090332283942253558239644354227612747822216252911809602039274735418141177640589052016719791279359234990956552077407623422531865770077793318968967636669965851180565147053982629444001927192092926487098264301553059711279894463135509190790229778811642605218449848611241515688767791500710714568612904294188879579770041211977623882749353908295219877772256411497592230818295396868081058835129841081141686071229226500584856125625268589428271697139391109512185831999762047826652949287629776398931431021543607315181200272722742858429371534246164041168559909554249071352576673826436797848108528999961215508160503012159007752951590340003820949980651236938844402301792464915777674018771557510069887245272987040177640094825134478108371014806419002357991099688579396217745576731542395177986459285676310672619213842806539585724863154833178327042382161960877)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1393924860826250577418209671578973417814922]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 395 s21 14848 (Replay.Compact.unpack 395 14848 304939659373642587007105734114267878238982477393225803398335285431655661512716507086039699790671680217774274323715043767434030686275969897749264740399245376740062388912725584121684665963443861784115324619965119526320953822933469521045727552356601010908548492368697322475828756320260996987597247537413320789706196058732804468441765618962137676028731337698046591288848738142417464788823863068810141999991053025939122546378776573948155918952681234015199508713007464993946476195574883263120132668820930797267157104241874078298133759259040322435338192662916055957598184850665109684676127890194333258083386196374430248841460533046376652548845569857759588074280224716449600883547111662578357548902506106028062096004324071567601708393544030853310980602800580950505737698143936452077004687208369937760201841802488972949457135051468605317292875441998093176705086821486877276716370140369357101616423851294361889833059529023872934749707479330662019492663351295597312459237970872724878775532298705537605755347755508131335498211697603981804905121023237826276622402850452776685722097326158512672728298613697086786980887859749411469068279782786495402909494720073688671233243987086173841931602375962082041079396487464688151552278680054802334097769118981022355763434573085867983691982892242182572391091059697882689022164025584562013393029782872694214785527673837346438950214982117033958648720442705750764564031987647768822697489631116002181352356855403038762301663132271416000881782941650649069023533752680679851720704599605721803761721933375058998849305099514815413884432958744769067468734449580878146700413716777258573962582151960871151382211740270833188806907061156523474482141949144200612866200893822136487382470463226540000846233889393343773087327525630237490468941177400564797999080024834290961962559926878632087432888163107246031148801337522100442051022590171955023619196998746933271523348179545373881945469545481519344177590934669317581935822838366576790829989027838554172121479542836720488184717073836171174592994018806038096871471649741750865826429972778008447836307972119900077506356100566543655989523411951354473736668228311037675799016366322728715869449)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195438295202539654474865754492827419512455124417923020111216640 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15242
  rw [show get s22 15242 = 115792089237316195438295202539654474865754492827419512455124417923020111216640 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have bit8 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195438295202539654474865754492827419512455124417923020111216640 : Nat).testBit i → i=41 ∨ i=44 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=190 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195438295202539654474865754492827419512455124417923020111216640 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195438295202539654474865754492827419512455124417923020111216640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195438295202539654474865754492827419512455124417923020111216640 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=190 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
