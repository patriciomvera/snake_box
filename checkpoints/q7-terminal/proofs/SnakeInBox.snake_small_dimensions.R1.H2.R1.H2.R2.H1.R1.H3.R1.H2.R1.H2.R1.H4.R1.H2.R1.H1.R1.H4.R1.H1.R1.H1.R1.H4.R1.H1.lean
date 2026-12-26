import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275125763))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (leaf 6198790635083801870468))) (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (leaf 41232692764675)))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 42334217674757)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (.fork (leaf 112711552966797) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 46730922074117) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673615379) (leaf 50029859659795)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))) (.fork (.fork (leaf 102814874558611) (leaf 120407060603027)) (.fork (leaf 120409073885339) (leaf 102815008776339))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043618172539877081226) (leaf 103914654638235)) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 88521223348365) (leaf 103914654638229)) (.fork (leaf 121506840682637) (leaf 121508719763613))))) (.fork (.fork (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52231030431767)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 122606352326807) (leaf 122606218076311))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 105014031999119) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53328528744465))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 88521357598865) (leaf 88521223381137))))) (.fork (.fork (.fork (.fork (leaf 8265006124671624741008) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 99517145063587) (leaf 125905424130211))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56627600613411))) (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707747) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 101716168335497) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))) (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 58827831861283)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 129205167022243))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 59926672416811)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292621) (leaf 130304007577771)) (.fork (leaf 103915460059301) (leaf 95119232770189))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 97318524510375)) (.fork (leaf 131403384971431) (leaf 131404458746027))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 26941189333009) (leaf 26941055115281)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))))) (.fork (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 101716973740181))) (.fork (.fork (leaf 103916265447589) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 134702859460773))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (.fork (leaf 105015777091751) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 94300641436780481776877592)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297241) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 103916399583387))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 68723570860077))) (.fork (.fork (leaf 95507501207548606221221916) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))))) (.fork (.fork (.fork (leaf 103916399599773) (.fork (leaf 139100906021021) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 1564735)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9371810785588751483038)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 40136939708425)) (.fork (leaf 57730333745223) (leaf 114912455614661)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 48933972369477) (leaf 51133264076869))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232641372183))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 139103053766869) (leaf 121510733455517)))) (.fork (.fork (.fork (leaf 139103053766813) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930162520133) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681061) (leaf 125909316706469))) (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 134706081079461) (leaf 130307497435301)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 65428391780423) (leaf 61029808136231))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 57731273498665))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150634525732254580904)) (.fork (leaf 1925227) (leaf 61030076604459))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361578709332567638062) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))))) (.fork (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153)))) (.fork (.fork (.fork (leaf 141303419347121) (leaf 141303419314353)) (.fork (leaf 141303419117745) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 66528440295513)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956299993)) (.fork (leaf 141303956185305) (leaf 141303956185273)))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))))) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 141304224768221) (leaf 141304224768189)) (.fork (leaf 141304224719085) (leaf 141304224522429)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (leaf 141304358985919) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 141304358756543))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70926889590881)) (.fork (leaf 141304359002353) (leaf 141304358969585))) (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3195157) (leaf 3211543)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3490079) (leaf 3522847))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391779) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3506473)))) (.fork (.fork (.fork (leaf 3522857) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3457325))) (.fork (.fork (leaf 3522861) (leaf 3326265)) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3178813))) (.fork (.fork (leaf 3195197) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3195205)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3359067)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3457383))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3342703)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 67))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 10201653272) (leaf 11678048302))) (.fork (.fork (leaf 12080701492) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12483387450)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 105562780467216) (leaf 105563317338136))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 105563719991326))) (.fork (.fork (leaf 98967589650476) (leaf 105564659515436)) (.fork (leaf 105564793733166) (leaf 102266661453876)))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 105565599039546))) (.fork (.fork (leaf 131953878499386) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 12885549120))))) (.fork (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (leaf 136354475212896))) (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 136355548954736) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [12, 0, 24] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 16 1 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 27 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 29 0 (by decide))⟩⟩,⟨⟨(m.bitC 29 1 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 50 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100507136,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,151735020720139,46182978195468,81367350284301,151736094461966,81369497767951,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648987,59379802542108,112157434417181,332092513292318,340888606314527,393665164447776,464033908625441,340889143185442,464034445496355,393666775060516,464035519238181,367281180872742,376077273894951,499222576205864,376077810765865,393669996810282,499223113076779,499224186818604,57720213550,62015180847,53959954480,62015639601,62013018162,178140481753140,160547220000821,230921334984758,459649822396471,477242008440888,512426380529721,442056560644154,477244156055611,512428528144444,512430675628093,477242006474814,512426378563647,398961164933269543421546561,58794086466,63089053763,55033827396,63089512517,63086891078,34536232497912903700552,178141555494985,169343313154122,239718501879883,204529832726604,459650896138317,486040249208910,459650894303311,486039175204944,521223547293777,450852653797458,521227842523219,486039173369940,521223545458773,21745864791,29798928473,21206896731,32174977212080062009436,208930563919965,477245766996062,490440443531359,543217001664608,477245765029985,490439906529378,472846644777059,490439904563300,543216462696549,490441517404262,486042931925095,490440980271208,490440978436201,481642737930346,552013629591659,34536448719079703908460,261713567125613,244119231500398,512434432610415,525628574109808,508035312357489,543222907768946,525628572143731,543220758188148,244120305373301,521231601340534,552018464051319,521231599505528,525629647851641,552019000922234,525629646016635,516831405510780,552017925083261,31947657342,31410196608,31409672321,33021464707,31947067524,31946543237,31945494662,33020809351,33019236488,26577834121,66311590026,67385331851,65774129292,65773605005,65772556430,67385397391,66311000208,66310475921,67384742035,67384217748,67383169173,60941766806,60940718231,56645750936,302267762492004626020765849,274910391472282,266113224183963,266113223659676,274909317206173,274909316681886,257312835670175,556419732115616,547622564827297,547622564303010,547622563254435,556418657849508,556418657325221,556418656276646,538822176313511,538822175264936,538817880297641,279308438048938,266113761120427,266113760596140,279307900129453,279307899080878,547623101239472,547623100190897,560817240772787,560817239724212,543220758712501,543216463745206,279309511921847,274910927491256,274910926442681,279308974526650,279308974002363,279308972953788,270508584964285,560818852565182,556420268658879,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552017925607621,552013630640326,218839483159155665702949065,30507002302834934255472677865918668,379611858025047785011482830,3723878398533908715133967536336,290175845748689986590642385,295012731564574974149791955,2416686261896018120986900336852,2505885644570463920013420826837,2525699939344351588941450088663,2476109802223759511185823535322,295005647204103767823323357,30506011840789485172599468301488350,311907879299243541086212320,23909610725211147210977,2416152803,4026765541,6174249190,10469216487,36780085481,38390698219,40538181869,44833149167,3490025713,4026896627,7248122101,37853958391,38390829305,41612054779,45907022077,129756063437054,129756062912767,402469848453376,411265941475585,398071264547074,398071264022787,411266478346500,402469311058181,402469310533894,411265404080391,411265403556104,391704363136410020340699401,391706724319651455163306250,31289353326164871090443,33650536567599693697292,394124871286943072905269517,33945864629959086248206,200133935993103,186939257491728,472847183614225,481643276636434,468448598135059,481643813507348,472846644646165,481642737668374,226526510551319,235322603573528,222127925072153,508035851194650,516831944216859,503637265715484,516832481087773,508035312226590,516831405248799,2525699939344351588937154597153,2476167837747515523381427867939,26714110299565811962149,37635807919851809476905,379619974628471217820340523,93181881081063554290827707446968378520659747344686,305892768649057683332469040,257527913381994995692802354,2079954478262363281442927644979,276870726549865660946780469,310730390442951855835975991,111947911480,110876397881,114094936378,461828554846805744978694460,473913975381508598435877181,2476177510334555939557612818750,494455678061052546466844992,2525699944067294602927847412034,24339961177120203982164849943744835,2416750342639204063090515775812,2060145022143449308805405741381,305893211515041635553841479,301056917940763964056211785,291385511383846930658562379,36750364204313750999373,228513546299462681098326351,278084965896596592349352273,3268312835528038054057002471763,291386101679666085457367381,102823137623,85080896402689045516132031130746425692,102286266718,113023684959,232141651959884456358711648,2436495720376259463441191375201,297423793991242605182685538,308311653576219430940381540,28042366043830084112742,229723062631056051436032359,478750269027835068952154472,484784271504135513069195626,102285480300,696981374102783342633197795423551758405998,232141651671581512439763312,232141651671449567822745972,305886569966464981196738933,295004909280271238586569079,232141651671449569433620857,308304126367774272855937402,2525627403204806843238224007547,2198811231504886504404969623932,162185370026511246986551563982979010941,113022505342,27747218134252147839360,2466236504464184582819367489928,470287788290532664729211274,1938474340153056681989179226570437772317069,8600633083084023788327799076557199,67797605706495997883648211980384342419,84567036309,102283776407,680645826161727554313344698854611398824345,2416744297419774144189433155997,105505788318,3723877189608053071708579172768,70456386216624327301416111297609929121,461828407236833154376339876,3763492480381354750471275680167,10304702164991478401066422056653226,111948763563,301056475002715806500065710,10304702166201142054406405964435890,111950074291,4129922732009881355041239863732,3525797111177821447951515521461,37634727005355653271990,301050276302176920407773623,4288292003014744089700254093753,284125610047548079492993467,295012731672674566863458748,3723878399419406515654096589245,1881880445346907620353327534526,2079960525695456527984223687103,2466273990020489111932176699842,302259054529800367040696771,297430878405763610013012420,2466237713242430244858865783237,2436495720376259463441191571910,2466273982050450724810612576711,36749283289814641971658,302259202175839138057359820,308303240906033336071000525,37634654943360616010191,114094805456,101209903569,295011697718145550341771730,302266581756288516842918355,3733781915305984538622387294676,691534197451538212190534726467527252087255,308312391481982579375968728,301058836456188620449812954,70456386216624323759461067773664432606,115170382303,461828554846790351815905761,30992789678531565930422283925426658,3783298311641415349487571767779,116242420196,2436528362258832773967503987174,479948568225676996370371048,479958604479581744309408234,400169500385016218778800619,70457359891139638563532955323616924142,115168023023,23204007592447390939370031166296560,2832560357779561272978568679923,25475914766627096899847914417197556,308312981777792938081489397,302259497341767518455140854,22717170333583424789525594194350583,2416735828444972180940004954616,295005647204108173386584569,3733780710070000138491606798842,37635771961429442105852,2276084959776151889423631807435529807598079]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 315813946212329858240632010933733051218343084515389031484202558765946872713458287013144672822128290472726521840447633344682473616261162083447314816342843527762085612880288316519240212228522175682061965486918070849026294011281935334682914038744499629101820464137430954098502831631347550222014017814944326333406899463538620493047375749497301864457581916480853846631533762967714011281032172581793071904762588358758456551729440220848109061778043693190380876525754271209087940548287487671603747490352056518945240339141109146386891879805220430131951538946685615570503662374093003816845309941099926184323155488309932654906590425640325633856422760683345985966953951015427803392901385460149133203762981934306662078248871109075579110939613755505992071760092339129232146193217947317741283599350824548045479561381448515567043513100956418679163086835664035746456980958929715958434990242386626477164797518431778753526102691598210963929434555717020682567135466706475807320519985811988249109012520730562997294438145279578682463590019528951265878893962497234610880554898543034026135606069977975170727681093131282385535633933945596209146654020696398902706566175653038211176416945466557981368195135143962915069331723336375407642258995553174472750500289499492755996135847853064048100747222183947275329001321882140957839396836689201381338513177413740882568701199622868903364657806625856040353596357001811591537920971653342541494979093435246832764194604565780530743510853668814629470640485870534413473902177066882749264050428193183346856241211549553832433819805022138614631807231589603750933375221270367338354797209996791609533276060680078736290357529418876695635303394097542562071041762095296387394166928649566712697914545253085489645476766830901715598532789778393534255835165247265631179955309532027554892256750605995293878640267884269880750547779608010466225597210007842875365150429885162600133179877314102822208250127224493762662048366272387303599537925022937095453170779762705579607478877996565935367893390590854558387889818912345014023827415861831441845178115977895790973448411347365838422445659463594224095573163959464047291773927004541578507701993781211454106752044673623861035778414750609410302341610320826236933614653044188839364542247755014745421587716081215444293976046556251459390291205773472728689974223371564345668085712685787275369469200011910975523658246418135013817000462359829229407752496961558822012899252461151783973466395790648518500976294859718899457628608333752580572641884226141479470494814625909752543651257461401381651044070484961649079387077181270033446349067480362507295760858548883053733624210359380319539837003808375612173242573132279968098139283514549341050478518614283835742184312098245449467106345167310580486814982459303676887227356335221045660145008801002703206911570557393753849545613676525203262381583096989706504248156108670115707565957490513805849375687978119730808193725572083981281355036584662397422129782489511709389316268455457342545839115971011614717228005610603507545125082462866937883961195957078374794112807430253544458844489636997606349236484275784734263581345507795319540287836306944538305231991302545209774430704794238053169717796459298410527735533145114709891413817317901812382783332316913970452172716587710701984388703271927133924953478225985229220927867677122380302740113111013670816510251123517806223759877765905663748299099302003267521505908765538481295081087226915704769680007410927770617761027194304674919549854191544063374517431635891782454023536791575220470912674229695095192557045795027018892145110466986653330624570070614525479600952351939272790451461502870170275192830355736558100284152591947633501752675294320030556660465951029207354010088560330235912730068789728222800721023696356568997488627783001767964012836973025334922348152007893842199283157103635449407813852779808774317542383379946745449898932800048610945849192954754252197799738757694192520963625017701855285006783906922935751100565236447511181079318175339971298060151211279431750104794647020927413754740120780081203457787234089524663155514506899691297195712779704755365126352448341304230218750902926670043483706246929757262243185519235856461035061670398674230684328495320972009943767073552057879943312874188062113884880635897484766407750549185396836074096278485754199010331557928440351406372595881595509481018471672107945322975575964016181250)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [253228318989209752806616308309103350275,2436488466673677722497690833412,1257898213499594034883698889223,303466651661380148934578697,3723877189608053071699988222474,3723878398533908723922275439116,3723878398533908688737902825998,3119681441632695635102310732303,116242878992,22717259503954093335991952253424145,3733780710070000138483015848466,3763492480676610742045980365331,3783299521305122741453168022038,2416716485631858351272060949016,2436495720376259463445486866969,696982703574088768684406086027454928884259,30506011840789780536692826153062948,2436488466673677724694029636134,3783299521305122734857977958951,36749283285420354081324,31289353326164871647789,32027223089113253712430,2069166696128345225447508863902661367042608,3109780340941191465814249509425,111947452978,162184964378319173067663356096038965811,113021063732,36749337333016075899447,257527913670278155382723130,257527470516024240295744060,2079965361398698948907810525757,2476177510334501825987165655614,305885979580639835958940223,305885979562621034839183936,114094019137,305894981663805400258056770,113020539459,295005647186089369313841733,20528274693986792055417305246896710,302259497341767517918794311,2476107384224474260752938897992,302259202175810550217937482,109799772747,30506011840789780320504639868670540,2416716485041508486718147039821,1822468994867658184605565194830,24015571418791378817272311907095122,24015403004543193405155310282773075,3723878399419406482655862362708,2436488466673677744486849548885,2466199027616526871086307971671,295005647150053944082469465,116241764954,305895129976429694563029597,163514598081719703039442622885966910048,34831632655246777520738,25475944477188039748974511996179043,111949288036,2466271563903663596975080739429,276877368242553078756577897,156867484428278604078075700368811659885,3624823851101936661010415194741,297428516934256594264887927,252695751842387430690394745,287123632921345234632269049637967237756,2436545287220325404174139560573,23204334447303388507430738125689470,84416120145519756447639098199015985792,489630011036498777707057799,32470161148251430589065,454574999821002989960434316,3783299521304906568672933286541,11330118072441123133301124215613253710454395565,116241961690,299849025120578736619819739,250569863037254002317940862994978312937,3733767409819642805337719968492,84416120135592052156078966266611766031,696981374021574484519590694426090201551678,6302337110022618790436580014438851363451876887006104818567,2436495720376259463439580763020,19959772940113096557003625862894478,297423793991242611088888719,28337117550869238256529,35420667275173707649941,20284846164662158320711406885868440,2476109802223759500190170059673,2505820363166608626787749041050,166172485690399667443894345174160053149,83086161844304760257265753474571834272,257528946796050265823351717,1361288325845743537990507529104133618471846,16772098722737419833344466591986353492928369575,23909772878986988360616,32321614270791040504746,3783299521305050712447506158507,295010370092931624862913452,256314707179050564649096109,17850352821311538216904864368563129,34240472037204135482299,3793203037191682791817545257918,3773395996563116707419159270335,3763492480676610709047746139072,32026394321216353145794,470287197922664710911759300,158857918561147557048550592048590427077,301056475002731213889934279,162183666145628865762756640558666683337,28383405307592000367756281411056071957966967372823906808044198577025881059,276872350151616307126080485,92450862609894923901971831521896032000503562900457,93912765676972954876231111566612350910775211070459,75532292352522034414901885734133950049874439526963719064294399]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 260311052241899755457219119017368233086713548552088294447231890902668225442554943277157191556615894788170803368945426874504746631596939268980736651482909786301359645754009575454581074488066956804294565072326259654503993964537507341772326933400266044069609276588850857568094738118907147659791823237332323329069981268186301262032674255911003829801146583308321240089865141799594600804107956937807242252897441723189476624119989011254543004982057756509001323215436535021288974468162363547837643800301678030504890231936666810859723789534523507885805900422385212519422668595301891623593022951101715672071780165450729104163059134630837538394672990737406210753493154886438515369602657236455896700080293093676919936635885432026626448570212013122263540947977141717149185076792157090958203939773236316312211864087742664347153511203125945335775895734738017396523932419994924743065680488803930699455949246289889297841570989215922086354304754076939561473095074917399784512001776855021135667691390693352862470453595521351163973072317598893635502701762364623612570385626493313978812882716311761281418705539061369942044721253203850811270347879359422747335141325512627035463195707281573229437269158641759476270375742577790788965669921017389885438842069249022854920276500278550198660400464197815010660828097898184231832821816866715353439748606785767421607891404533572358684726721024980678801092822941144628689253286101468219754231971712840731467497803857258923253246825578905291552056812605784942591488854117065306319845768445480748975802373301945796510918372262801240099801402622366841203895923715324868409347798079139021006777530953767160980870500940404900965346330766099435847611569102704873944068517602918374198337508757029217833010425840462063884824162069576656068168488808625267366898339245529983719886477827546616153657925039761851640961388157023902084208352748987648864156099155320790325618090470979846688108653917813128996380323056012706995981024325889721376397433611530702955924033184818084749081080728268187276683830016928852393321349221562682975254412163037130347796073149605640375695582477802679288413876231991233678335423143453874844025877487960525094284570643677143651696397603286247600476456104556243461892366355628619062248041713226157933945170195471097541194218756720905407977800088750048344995093079327865500545306918001648191209775036418092665509074899114495831856282091052843991828823714227802701827187595447706628616017742493772000729094322551378264533871824408617693261766795926965121554791947401551541692769697679725206394707464868636870348694737785478119862916503792858085921275297749399342529460746773362773637833841968013186348835410015190214189627116050779257146523064621053554252188779126126759199661869353615034677425414211548398367169192361042877953875788646053363015252066605410425884408540537919350334236535642751932441474057466766305822568418231363053593644554763384841044946308196346011803459377123147959792490059872205012109513722982534997385312144018310983625904901774084785272859321937348484536693101979865731015943471968770065540051134972977684965443878253006214088656011448287358591226653403721299803635625879301337369152587438521287362741814650055725202698354310213394287497066161576369397008869688656734606330732)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [680637185043761743939122031412482794525756,30506011840789780536690616122512445,33060384698677232178240,232141208409159846461412419,2466254643221995685269370573902,2515764992124333326563903804544,2515764992124405384157941732481,2515784337298918632445968389250,2515783127635229254868411618435,301058983453634264909747333,308312538371322039957984390,278084522940520851268703367,2377115705658155273135950140552,2218658173032152683010557219977,2387030109256474025168583267466,2466258271770738362762127217803,2515764992124405432545580160140,2218641246004390540363750708365,2278072040624667082946726859918,2387030107042468368978693592209,391706724409732243803739282,2466254643222374073399976662164,3763492480381408751883483223190,51629113449144123657910767595816984242545309434959459308049594,32174472690159508329659,34535655966782998516924,33945143970446965806269,34535439789602838222014,27451890065298370401472,34535655962384952005825,29517817271173190390978,31583672463447323907267,24795162540335207421124,29517817253581004346565,232141651671581512439567558,31436639013189729227975,302259202175839138057458888,406215605132538870822868169,340930363327552033328272586,442483380261475680100226251,442485446314837330269508812,336094070185633119124133069,324003336069812544786797774,355439244482743809409619151,308303831273901293110203600,308308554216915279507526865,305885389230775280165754067,257528946796054668970464468,297422908529495076428682454,308303240906033340366492887,279289906697023172663088344,19554540751508868847492566442054884,297423793973223807016080614,1257898213499540007081870234855,1257898213499503969488221246696,3723878398533908730530352501993,3109856503562975099229216085226,8600633083084024328786146398639339,30911660032861337989466484223644908,35049271596843900279592537636476141,236630168396478300677392952305434891502,84415795567524424396280674722102875375,454574852247050402700891377,493256788495342665231176946,493257378863210619048629491,4090253029095270880087980479733,4090301392622498481251604567287,4209138803052015969734732485881,115168220410,4129886453165805148516367045884,113023030525,105504216318,105505527039,475112864947218479671547137,475123491568991181428036867,109799380228,109798987013,109800363270,282920816586847326348252423,282920816586847324200768776,282920816586847320442672393,282920816586847328495736074,282920816586847322590156043,282920816586847323127026956,282920816586847330643219725,282920816586847320979543310,2317687329479453365614562579727,2317687329479453352420422849808,2456355958758781312716815471889,34536232493511633540370,30255578934535570724115,34682797512225863111956,4863988756925355287,28337333750042583897370,28337045488880106607901,28337333719256258319648,299849023030893115283379489,32470161148247404025123,37339633152164432024869,20284796639806441709977091107198249,2505892906980683546669371757866,2416677798529620899475105158444,295012731564541987458782509,18661797771563159662425473600722223,166173459780896683451945461498086233392,291385954105665107338073393,295012731618624756815861042,308303093296032159240262966,2476148492572930182314990343481,2416735833167861145145346495802,6253324199153043715372595002687918445378619028803667629373,2416739461273719756116578145598,4576066273292424512,162184964378319168934655794120283395396,2317670402747001198388252251461,308312981777792936201655622,30831778316589461103425851427263817,2069044412101957877592075401446315618080076,3773396000105323926129932506445,162185370066125326029605977209815700817,2387034944959824541282809681235,37192960029468036306261,249913038346299138246847887147439756632,232141208373131048906036569,155537688445777277531608459808732091739,295011698492852656843920733,696981374102832883205835612903788915725665,302267467019816075650635109,1377629194593401295419422526826369738511721,2545499734240176183113789085035,2476164203885642158507327034732,2179039251643550627919248627053,155536227854754387459920287258294359406,308313128739189992433128816,2476109802223759500195002422641,308312391481982578569745778,93181881081063554290827707444311542904916338021748,2476167837747515523384649094517,2337456890013122228009368130935,2436525944407211570107343934840,3733781919438559667073521161593,264782796933714012697236859,2060145019929785945975989376380,295012731564508993519981949,2179001772729533281170834888062,34978377824552296486271,411048357058066173695497602,166173297343346817027320409715485775235,308312391481967185406956932,27585226001110549700297291700278674,28883389355890008650011861386040724,443691420259010822885676437,10170294133399294109311005329425288599973434775,24015403004543045831202720606360984,108161737351776698226063198325724674379823679313308,3723878398533656513547049145757,24015571418791378763220315990955424,10304702164988674459872449950356897,696982703574019444042058530777271878260132,3763492480381300674281539540391,2436545287220307378776486647208,279289906678997778231399850,2218658173474874540779586459051,15578673405128584822055051307128238,1901701996037148371663927776689,1901697160333869913147228951988,163513705180270131314024230653755332021,549962108708018707482251286044621739857334,2079965362136568718453262357943,34535493832798366832056,36306615475246240863674,286549955535177423356171708,10304672454428764718536550725424573,305890702469599640033039806,2337458098201018016701543388607,3109858921414632362678089487809,19148892559436573398894741836928450,2268127411667122595333709862339,155537525928988365603506984596575098308,287759176754973586400646597,4107742508908418502,2218658173031756291474678879687,17363723556929452935472018985326024,27585275530803593029029814809531850,696982703249649489134464017534816590239179,37045314008291889780173,291386101481450518387627471,291386101679666081696847313,295012731672674566862411218,19554580314809042693171859540841941,2416724951802412882353000191446,2337507670653596706381431477720,295010370201160965587342809,1388516896887678726222996641882120607733213,303472260534549017392715231,144902403888464179111295630985744356832,15578742729772703643040896451089891,2387033729982698209565729756644,36455018197933184128486,285340734711792596531975655,298634195694498312483771881,34831632655242214118891,2278072040772331193290857649644,35126023839124121130479,29518339723916216669680,302259054529800367040796149,286547741313379242513241591,3109856503562993133419739551224,308303683537808117436683769,28042438110221288936955,27156489905753658496510,227305653569578170133059071]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 43814385603216894163959659694617974066829164450925172519844707654086019827707169432417659957452525806018468237537595220287475579399255825452465633567508691442087458893579951065593725492076337348668046473990491842761524459153974004842140182978320101137558692204647846189567299650764177750978662385620782413151498360262484543558835448102795607688788726011281360727545579913306848682370199264135009140405423673562305160479631017970394977768706301269710953337486782440774165621404478985551055847035342958183040531265416362582589920938642271498407256672523113688981980699523988315082044760743284657853461210644528693990739078696258772775601365652402317005989977561420584362128659381879583728499077661366129786911539369502602262001320493919510597324505434007514303620419940290797050811133698361973638251668880151722468745601091170004269852669680297792688480268362214620742282637903156759876306518180700130125699759709795423512990489551014979970284661089075628631948645108184203581385078578571436521840479167780565116390025385546667183446404468143010611540847946871093843967165702371411734988222685807639162324781114002000643540559489689835314291619084731666374794962408186596408881406310193376827418388182096822110307408898853040140363175882505751820137612054442879718523322714415420603094927942411789265870479710998926883043667182617111208707609722026274756910539234644280464247866423649979091826022390011492520675619873820262289171148566917643293279170004924821539955454809943822006927719687405886468916902439542139148228880236197597650887745722623562700147896497671616061703899930451335617227308980624091358989644720026741548867998917226357045084870064210206286845639752976155906338589909848370808749840179197593669648697162299540004426619390967254873037672944952856164988733662107433356820578403431768651973298978306039449937948600637669106541385643373318299075304295533619997162792996487080432289150359542079750648209369790768541291458327924613568462570110797985557828017274627060438499362639818032812907007527255491177397524683938939564789644530363248378551636717253888553903145150370995449665171741003412061167662386333134772447179274662116528807576080514188404084597160995843312199052938372014086624297791321999032844321607758516365656850209886502514646314665835396072419000181082442833118044422843753759849318310255859456111102027343313645160347477913313359629887197030027748297174172027825033355470948236232854428950449189139444648704534035646242422258879264389440406877913083355811419199033837261992811739611368094921476887167795389895501943334565815092333129747292412651739470465500738276609677485634225856893058236964284513582111384983595970077776590428422051207579184379421445189448457093335048970957761479768532544790147706417245407715080175955357336395046695177514125856311940594900407219848337547725445015675313545737389588915105060010866823994779749080613936555306935397991566229570871422931341638070141477020000715306761589404933818964327567417002960770301535200075992194694874665133463788003303955952930765997422860351399664698250365914504564298240790289912920748411035660391465252669963385568247950852211744786952114812170151367870112233581034121583554694124459239797493699495857361290279432887514726514624082758617786898477386998694627170784125364317796499343193134566326107051491824824971259651842846756966718867068216712398040365648251171718909653754693191353037514088478502823934632861005766930676495227492775761897718426843681214326070443316877920701590105955330728706278557511328664304563924288384606131805082139178331470328147073226229754157856905373403071884656523577479775547069498835363834976612477948036938286363890266291432914939395014028583741738356181780)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1328622551013761494998710803400496244594177,1361289658887129440048280389664088835233285,1862070986719092325309359887879,31879811277092125316617,37192905966481298560523,2357323175976059072650696005135,264782796933714014039348753,736385646435851453441022134830014390995975022057887256,259947093583189105867265562,2476177510334664067738701993499,3836152894397205858900489783390719197829010972,3109856503120091105275994412573,301058541308287839143499301,36602375944750834128424,34093618750726335108650,1901693530899485447494716495405,20852842772501821809555395412170286,2436487257009826217531498337840,4143813095423579697,2218658173032098639815028774450,168167626213903181131345639724951934517,37634727000958949561911,305892768649011490688341561,3763488853161210035830299432507,2466267943767591090154230519364,222466703393909317098968650,2416716488878863639194500732492,270827720638989863851169359,34241282748907394602577,696982703330798934589699265315005591983698,32617663014660034664019,257528946742000473762338389,135596834322724938003780128137981990488,10142413177601617588666006243120734,34535439789602838320735,299849025120578736619820641,2386991415807583766335438624355,2337456890013122232409830594149,631635859755516942799583184777927449515628,2387036148129485328603557598829,36749337333015270102638,2515764992124333326563098498671,305895129976429699126924914,1901671769201714720458137409140,305885979526585640750290549,1355848464654430051048671358871071753246328,11151712112846314364934975364545932863846323838,36306507388855183971972,2436557382677474330519436203653,297423794045288006176937606,34979170576848733148807,2466258269556732706572237543049,302267762492004611255801482,35049241881443712377145271124760203,2079970197102013431823213237901,285334093019179959473772174,34535601934582855079574,295005647204103770776639127,2387036154918913922263687665307,74445774203715786664649797383481398941,36749301299813494134431,1187040492654556085498254464893342642607777,2337449635720280714297320445606,257528356446190115056555687,33797732162838648166060,227304768017763046341252782,3723878398533872664338930374320,264782501767774641478080178,2268154009510857614275298367156,24015373314535170207209913720805047,11107110622449821144963046994798001462022510264,34387757689040325973692,32027367213097422034621,3723878398533602450560311924414,2387025270896468041701338912451,90989450219101622767268362187481719517346709640904,1260165177169609706096111527340017896493736958324053706,243021246520722781740603084,4090301392622498481252409874125,276871759855834540557342414,33797822254624552359632,276871759909884328860096209,295005647150023189973276377,37634727000954654070494,20284826335851861729320266833139423,37634654943364911503072,22717170333583424771511195684869858,2386996253282290156061313079013,3882326258719940343936451811047,37192960029470452225771,11062509097488693951017125307846814380531062512,33945143977044304172785,34535439789602838386418,138255290195436806990606803145022510835,18175247753479394779215910989207284,304685908918776304995669751,307104351286161486278301436,3549205980934084350,232141356920010692481390335,232140766624200333775738624,4594082886394812161,3927605124642084610,37635645810052944598789,2525689065948707464516047214343,37340443892473248225032,37340461887071689807625,2387032527107716926675613652748,27894846077230726387469,35569556421802632582926,37045295993893917234961,1901671767873459075158502283026,47815762257045511870227,27156868263103848158996,37634745028553745962773,19960278086147424687383575307228950,442483380261466868974720791,459410703171512495842432792,276876482798848542256011033,302264220284781502705276698,295004614078322860752017179,276871021877967608932833052,257532193801309606060922654,279289021235282238562309919,2436495720228649453464509323040,2931588307957733810748174931745,3525804362961725590651708675874,3367328694677325181649181906723,2387033729835088219379450681124,3367343204443599790203704842021,1881896165367509749794790807334,162181394238419629127263435800323299111,4090256657200985375872209491755,10304702164988674459868046803375916,1263270388984785606976159265425265105311533,9087618921352024811390322480584494,1197921552703522932728223795431397799237423,19960169089388443691848181800867632,83086567492511346599498405828904490801,166172891338591740477356867314714220338,85080896432375420415290347995272288051,85080734143412215417198796830121137972,169496691514600756586147933799960254261,11463938880508502269021346771111344082624976694,83081780358507099588829801397086459703,225987908146235002309253588375153841976,2047375332365407684828060050250197219022649,763345238440767760225959042261213205674707571473127226,226095842306254599969642299,2268132247813176961412035647292,2268180609716298340578940163902,16552347919230330174861205494044479,253902993706008952314042989545632241473,305895277099960736231200579,430393531643407235837728581,2179039255333403841418693580615,17850550900179861893186884204631888,274453169950472785764128594,1350389322679107626046644106750268573063002,2505892903733876423708277282669,156867889997223168684656622728185386863,296213834703536110908839793,281711742977052348728219506,253901135869125508853241717,308311653576219420471170935,1399410589795486789484453142734697555498874,168165192096925037625081061205566560132,159525534553745060491891372874128168841,2505855422014873001692840204170,2505873560772702162530139641740,11374665109683054191172298726102713861836642189,285340734711847580704872334,1743219071688496655301708257167,10304702164988674333771660383983504,2436525943521749829174854391697,276871169560024181851690898,305892916078840100493891476,165508034357877941549763662685065451413,295005647258153567937763222,263573280728146656814143384,160191284663678515975019082395018631066,142243623378374542994087395796564580253,302259054493771569484634014,37272306354354142867972021413906551431710042625952,2387033729982698209564119111585,2387033728949644492846276319138,2505877187107439153046144161700,155536227854774942888634960038787553190,232137667138887787992848295,232137667138881190923081640,1377623208848193737624637318055876428961716,2387033729982662174168150742978,232139437827973541247883204,769333376514938183281096691140337805577149044669847521,229802316458865347717670932331832989528881292334788027748700655120905950599159,6302343100719703673858792141128162047315924073261844928511]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50251174184020066696506120754962102808318931304539161509881864092806288773808559577754389316917678150367177803214341016806731070454437307196156180246968067029549536068465247814550861596865765833443837286373714856662266217488345453632858466516124372574212023815123270062663518446284904007223223911746681133118376944935349823582040070567703499533158803364165716170405842255023786634854303816724665616988994720741503020364499626797171715381467554903411420000876499978374833166280752694338830288786408251881104636778834637344922227983245818305268278181319965027907720316268740651210473808272087876325533176736121974848587062791644039279084904119940569144972943551768125069285230100767264784431783941781168451014146860062228826029946795210555294109581502500258231800387243110939099221876316763326800675883554143508283259768768016612153406780163730905305725488522080658892151771249892707517972026973975666639625674730726582801508238971713563827886156576667852633007559737406678825569077122441298001052058447094655251489219288161028738875415502277270281733887289222562287006422136196943080585520579541979525890339597178716080242370220430188040539347336224684994984122344318296260782245422401195666601726415780969604561340525646077169039232771418811774499075441949779466251782954893465763436419894625657943413112546190239891284300557949771554658993878361370286825376994393392096171935085811199568710409422327938325896631815282953367310091253100181863803464919701815601123392334549881945757203723706900174640978259699006570825918829947980483672806291910084488185577622843884738698618082487553208619661141457609592068429392398249596272093362236755406504014732550461098385855566355732103005453012091696923437888808616681254267420932636829314824141881746855261984821742674131973999957160364175669227451529210806938348079314251910275196811795290529625840999411215467994854187513457315320760306340952716843891979894411017888551619882830063881582846029896965794351711406198307080829698069359253586102665311410782469844615686944692214958727411622194210191776642308556715667873686423734697546157933260479164374461319077073036415974550908521983082431324365062334359756663089697506868025529428281374144523084024187426436484560910841157593927968023566181448581593206249985530126478914583498679105914672040492614200398896509195080219191702675951287906333207322369174169450169342265940843634258388242982792811688099522494112170793523311774787311707644141782825225423339372133480446433156932983011493178292142995049038185898040952156577138816793802373801822773383539497763026856667309655655721351250679485372614271148792699151769973324042536785067244296874882698924233549218459730950750881796577903058983171047997225657601261214912174299246671265284437820577533218231531122002264085215256128044347327054939341730036466839985716117301431128893958053126235511800780055974351905688002618822292023075710115310358991106886861202524699727122069420048423991664147665166587071131874984600253176559510403208712570858822643233658732291381530371046650550133051129850194446401940747000710568753224017110234133026294667610002273546043100115830042318421955877741697842862690805017719989625851142366882492203431412916258085802527973368676671357522349279449880078350844124863826255312186312507177180361712395371434172902807883966045092809306323647342015064166386679746711316383315201220836609848005458908267092784285103873380012848288042227123997454026340156373634121244083663063344191473182378223248327355727317572092676415156994342859569670521820888804534178854726397953151096814625339967230860185179965594284070094438310950932785337206396339122477120288186790640380562200452963872193456487815289412652782926416117798684855944)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1901701993380420958878332622996,253902021745186611139287190,1355837826611247120556491958693208275294398,307095495515865831752833217,163512407106055497606972960848680130759,1132587337281018326495599367719795971594440,769333375756538618635797376764327510612927168849516756,308312981777786339131889878,291385954105731089848113369,2416716485041508486718147172570,297422760703314519340652764,227305653569578170133158110,1822452069906255648387078723808,165508845664166816709109368794273290466,305885241656822690489342179,169492148215240293500751020913695135976,276871759909884336914471145,301050276284162521898817770,2218658173031756284877609113835,3842681952546502449131768649965,2525699947904559663630645041390,227305210955813391914637551,2079960525695456534581293455601,3763492480380958365525756188916,305895130102515090966092022,4278471909355921905637561997560,257528946850100063522167034,1257898213499792219662293145852,165507790830268679532511307703632533760,20284846164652564932834603175614724,8563954436618376301135137823358614712854124806,461828554846766162560096520,17039707665120274088873382851348301961787218185,3486306342124979222029353883914,302259202175839142352951563,2179039251643928925887216883980,301049538324314381729175829,3723878398533872686337485445399,1812555803146926324958976579864,3783299521305122741461758974234,1339494970269310793653317756845070382799134,1901697159595784008221312686367,3723878398533530359980925163808,1257893375287558382342231791906,155538175223607765171518508151464794404,1339503611224640976504080513083081382500646,3783299521305104727055732283688,34481265074602114824066929286813993,2436495720228649482054496196908,284124281611710407660214574,3892315606715947087957032311092,3971543769230211425550576261429,4040868417629307667988055333174,3922026173857911161597739407671,3852701531657929866203388451128,3892315612915062035000160426297,4050771931744475763144120211770,3931929687973079256753804286267,1260188561508044655911585185355918483312165798616963389,1045417887567339584087673761923824240171326,127614975214273275823576868114226682175,8564166793420803048093654938728425091928103233,574723100131062676027248107208826841140151016480708930,2416720116099134412850043918667,295009779797226828402891084,232140471368281353145555278,28558900526089675608294316799990096,165508845783010271029999256279255357782,8564177683784798918624673400602329491743906145,3723877189607782855722345994687,86237161112369177045635057312222800713786102651339,295005647258153567938288076,769333376291930731295465842116767679215010561018173903,3525799527258447132141183703504,8564041554221706822344680990775962739557997010,2476177510334664025948669974995,30505942512520507732433790361704916,308312980876996044913449429,2109703727635435256167126374871,164842446616102005132628977885848902106,232135009762719116714547675,2139382853850607218198875576796,2466273990020326920764349258205,84044908667263852819730422567269238912854515522017,93181167174071695326108260176759104406796283943398,10884048717309465656657859517044012321408555495,232141651959884456358713832,8564509847899119299145381173642162036140939759,1862080660191720613992047614448,2337507670653596743769121790450,26714002281350650698227,222469064811362123680356852,301049538378353181895596535,2337507670653596706383847397880,8337506158455440678925061725823356565633129951542466583039]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13066058722054375984207739727453447554507093459398573665039125295508157955756766189670393931987993604739978945668995579821119297776723391897360058767097611677121122303662788637861279941166257900085258312879325849527497035767219203597717149330267265251285320398486224178398680655055598331825238104094293304983573809877923382995579417018069318686242536931771408410359847611688301810167241303713583016103899344838618904986055896861854024794785917659639317776285513348137331137735110404140115012443083766077938511687225193837402952186608091084658373632084832157677380841156864599241425044559528120075675774025885805308104102699225120554292139795984465072940350453374983792804088061172138120084050328592458931510519134834624999782507305771275334031274482616971817837872991350738891657466992404095422492739809094748804524458542217657826665463867159249879579958367083443223380288363793423325869279892057039215109326549170073589231844423599570100978852062645882933813256995832568107839346941075748505811757378644285898188541240102260127988304539663267528416131324930279280177412403906462389080481542275420896075248660540878483224702183405510225163732447298036097749600488863123951097597393981514778244311040126373492800536324810943315166280040390089705836622964994705874629731045126860396900388863992484971473705688156225284770965123128916354895846621131792046134095626353833811562518295072621342017146596590335785193896301820782574755115712955178232461888474553755801961514589937747749380528360384513694302854299492855589633777790768525137500113189784705651120517445427590025946644483251004160863542009115070259702686694772408146169595870699733310138926695527961147342415877760112727117302168304390818356315130840388498320138617405355955687021992038617266714294649609156547299379060263291863359103205065303954364922886555839201300935679254661569120574294762702943700660382059429081012066323337515664249196692870166654758321717316739564691698899187397967321053924189288387982700786360814678684507379027064545103526700180997351666730929677229356141195950020955129329423636805537357411322612052914018910622381371626650689812014504964250116544649710737188887883853463859732678916037697071110921003286267027017780136728545104215114114333674306521833330368021894495030427072241757393023480040314320919851385471964409336122674056912181176164399650062375049911362795857279442739339183210930313803823420530000196357963479778390114843561346314055359684829999538249855405239650600526303268057260179190153602463269906984102997581831478441219309490620095504337519255469977378819130486735242078619486163139086111174617278543759370991572611923592173653276668410804569810963491994985020287439672499639012360227677444819985109815540475795962954702861079713758128172807329714398210586628085812203249245298031930558780615827233030602716340787357204525781501087581489668855833379287279766921088786218881629824641860023061198294783391469599381453105722978353280979584011069860532171980378688554585037708051846834385030262222513841525178486090339074264739255180780244929722389712079550184864715813300464512215289579283505743413390349294918562840836255570541016001064658947751211799009698630701411533862468997765581666043662385927537995305159186657621381969108400324230081219529416792272277362449)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37635645818847963879939,1881890116753464543982989548037,1881890116605854540605524744712,3931929687973529689284308769291,475120244689819433395427852,299841940201654579430201870,1045473723094946712553538922791255473658386,221260138991747494505650707,162181394238416001906830512773964765718,24014927625895668190501392358087191,36749301304219057396254,301050276284162521898293805,297422908529473087269968430,31436548934595548846640,19960307762851802840660115499063858,30992789678531565876379096182626870,745380460314522058372153079536384213735163449879566909,6228816243121226863909629223116287410403103902066188360293,2436498138079459798265374579304,760343313363891992106192396237804159391348605891648107,4107749086650341997,1901675397012191247867096078958,90989227168092828096227656559362887418101805095548,33945143970446965906045,2436498138227898598116036319874,301050128710209930880227971,31436548886215157979782,1862084288445315304944275397266,160191122354913103394714178018261080723,20122368936631224314107737525557909,297423793973223808626891414,1350403942564537838235371818403174439131803,2436554964677522463775326411426,336094070185633119124232871,2179001773910124906287098075869,769327164374579959639127584500526253822930831822166964,31436512846421143690165,1862055270683437321935680576438,769333376514938183280772073532124861941494176077978552,6302292210865442960214705509469041689938856851490256853945,37339507038180726315962,31436620998791220075451,34831578539479455079356,499298908349729660140624829,264786191134557596234947518,259946208121448173377919935,20689959497721183594624232047254464,17363723556930486205332934054910913,20203587747835532169493809677212610,461828407164722774384024515,285340291827831633759869892,154207811155368126830118547035684608965,146230658279083817792557353573640313798,138255290195436806843032850555346099143,1881891329073755308344841182152,10142413177599551355144972179086281,1399406600569848072684700275548125302627274,30994017786378045936772819428776907,20203696703488673520364641367890892,1045415228786829446086997191256831389113293,140908553385004486398664453036908518351,257528356446190115056688080,143574068497001461475301993630702509009,84415795567515961472821514555293178834,33797804233626825137108,2466261898843615327814699457494,295005499630151183516179415,1372184677047283867656652486919145144261592,2545513032424336043826134096857,11463971548945603791234233462497514593498176476,15578703138663103190994468156218333,4468072241212070883,301058835699517911549025257,2466208699022831342420802280427,6302292200999905418581658268292665378838203072938813299695,2476177510334555939558418127856,3424321359469477592681357499369333009345826326023652936702767802915839]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18395708026657574568715861965240113981730937026396370596016111261312309825902717193660411310742877344245043154930225573773788552546377906178643967627761123720751170199720349672895088963337509691414737787067355466592711910167917090938519054088306519971751634431224779933904810786283295553692898232636392552120135462747389124239813435799341216269600210469655873617936762104557953831730157118136655640871428225017969324010145420824085102979581391883165748942059051933706522516650425017519761585791862277768950078973090506914359651948272327548029227140481215450473619149892297696042847613159389455586862688779339152704899565652850730244829266438125821955606725650364464999670150283238471708175319601362820647933233051912354824082204843450520255294345018200048335862674104234229837540016755571427772622533861895686449889271362072682027864639802373879197906534464576390591186361868612249974129682210974194388608878693321084088890167315456195111132046002526767858266016513429256952145765548367109723227501886611371936367652735692484904926914217895663754040512167329306752337406621101825035609761579910357803551071216976930459451387823632799947690959067852631067895795892569717579091114652994297429662426850120626274179806760835024572172763012252922293679648218825887364827772349786251911695213506604263322382160847604585363830616092240814488018530844649670114713673650522967286164256389773450538447121347994067478876062628317367801415492228017638639383574669544814802527787133695538340687776515806494557962101443308830179969919414256555579088433469187295770539474836764717209400760376442912359454701976097672759472015643038604870776169723210138536483966430823192223715846327366567482993794912766131937479168144079544775434581886968377167052709268684807860904868642058837660395817779511178588321398251732092682394039958710138937883763853752038042359104412598216113996765133306026753463374284946601931497196472889849725771966133307098962163407237203388018253714872682583837587708868188522378809683922989368850678644750530997402295689631926882068341702150867622494731375231574649328034745337473238912703887814915662541058749529772767455595716636560103122933674651517133634800158899658439243417901499524313615499499591848445320406806288723414454368316288291287226728566203018356279812339348687467616301952009923077671805784928703986196194579939347545664010771791670136151743573099137175233598810550518021246742065662074831041797207273959980674966406633184195034777021711929446749575166429386626256130733793952452995527488945082760219030598623491520988189358344442161011302541697783811399346694894857335013293937545882841439278361701944957254312086487028690258600490250938371633751162808698795036925182732962937206003914869975345825130268642298679691995024625793445228297563160400764339108665297322557731064850458692851825616323481884761350267823297434112850097297948612708674678976457014890226719464181310471601093350076149290442512685462545557719407929563512515734131486300026964948603560769994880611674359699304439717059886139414535270002644284847993594147448158859922282385621996588493692176158173201168842700460214560593071607796938519628737127873946048742866215985654211435976634046649947157340283234208)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [32321992601750800538680,270827720116710870238633017,18986355939303434069415758684757061,19554233678300153738653375117040717,155536227854777360888154419647360277584,93911471977828523793493733340474875159114528201888,1285060426521840917223159052494453521685670,286547594045691218167340199,276871759909884330202274985,276871169560024177553087659,11107110618461406951252113435953734097716649132,11107099725436439693977067502031256528483261620,295005056854223827994549430,1312281021790073966053013808782759809785017,259947093583189105867463866,24339961226686310358480019850042557,232139142337794793436716338,1822447234055403237280703487328,276872350151616307126082914,1372167394649112762597458120581828032470371,295005499630151179220852192,295005499630151179220655587,2416680216823981986503558208997,2416686261896018120989047168493,51628696565447985422812992023412767628297091320502450033401343]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 47544469669188097169753166445489956402491382102901076054072658149003390515191848488960430638223176259590568429477687328127107979057069687993337208589521854438347330429687342681263954655521574768410574339755008373975640302313645404840394005429212627636070993888222040191134743384996742655563129890533192999071743977343065286089572977724828743710703023085862562904053845125827139343763181909181888266493461399676669282577804838776099724086217232699071779697798341613657458418417101363801545356172366893923248144576356617725600611084719184035509442496056057868544060263070347809067938583908416397429790030643127922133725361519663289277651865282677685154590903351716221701241717573121413786015984329343638327705987373160696292101442352983848133219230734083103233571992850367606738895899555724311220185761032065205163138879149715653678392634364584305167499330334622673545814026713560644909472813069870097872384417030670257306408459923862312141217551593790253045187857511300983670721250039715458836546366350900172149250593143049873986556159725697924873971400104326636830210969357744694198636685858946180211364409856655554217104508132083589874805425657710469364055000455048285140939701407134566566409637067731068705705217501160609612367338205925828848498767599699999091089690625783731305849379828841399889770987535384217178834823333572315305674628287306156870668844873946018277759602056890215610172999964911653657612299191216937227687795287425866667200081391562659014139700381881479205575911519700128211375068584419179829651972102635254854717876216192190501522498500259842946595257233584257361723969450381848410136147890005294680719883435722834593262066773766416432316670361151343274887432963638641339304160328301524720063482438638931541215706313340843208445980340721657426276880551232084518809608114634187328488162574837702618524671919581562499252944404416968176066397075029429053470933062442351825460904711097586587123314612506025981819567109175925168531863385171387789445968841733866547295827789225795662468072482982985439380263386965074632697161743464082724428293679582472417142116750836763974353643315934282642935887834329509629492167653475383271926324075097041058011685892480055374530823591762538604590729083862133735281653098395856535979910882671137795958699977417314106285536120626620622479630053890854588067654034456919252568560683995596304932713198449683829484103489377286477919874989654274339963326679438742462905508786279572192842972304335531724117559195194495574085696587561982641707686168890087269482500624439388506142379840782068951262866155681993249132352524365397145330429529275192051267800047028043389469090647623257096392934412484261528272950936352389027328271821517668273419699590287694633204309286948594480278012755005532583579071276812102322961751592537043228105748032879647513447588327385181712437250246749380356116639419350323738576057628856484770921828344498520070045892840032687955336139522745464487827594475349599272240782144346131144)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [90989450219106941139921722680560866393247119842819,15416493386689754300513593473179142,301049538378357577257623047,301050276302181319259102818,2386991415660262021921964727910,165507384894864844945265952432606912225,2545513033014703918377827081954,24339961177118580614634365438303977,37634672962157171810031,11329998260477418460732841183290361557446303473,93911471977828522657658934086607206850263174225657,10750233357081648259455458907449263346312814332,2297893587181972508024955379454,307100218206544119268908799,10385831803403281015463050269531906,20690494353107233696700559842615043,27451890065298370502404,307100218206544118195166982,25475964284228668315058909844971271,301058836564314606005329672,2416744297419774144186211933961,2139382854588404916955612618506,618748283204760743944977408462853621325039173721366730402313740044,3723878398533872699523302989581,302259497341767516307955470,3525939764424463910002217852687,11374741344233143026665970424520516869722545938,10304702164989264179208858186850067,232139436386788674066751252,20528274684314352480884928457842454,301049243176385011509763864,20852803126980523401078909984087835,297423793991242609478180636,3723878398533656513543022616349,160191284247730661151727746355514318624,51227182793619577203078661077341798594859455390236696220016425,20284846164660682256897749648842538,166173459780901520631125590891297840940,2456354751309061566943063711564,31731822944967077961725,51629138007983797104430460624435610059947573335447660424732670,2357267557714295065874288189439]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 112212277482834537177614842709010272971649286075710677656135097557364461744662360655502866478191235629269349560948336299085240485293875779894632826839720293818793093058791677736723521258870447667700976056421532764808084434200031131773080646799306204265811672871258872401584455386440489369517238487452532371924316513575422379121700360874385168560192694683041210847951138014744919139308845521511264658740300315353672720203269545234722172831844793427387675571837892454430790310968127124247053288637932996561639739636264013539973565443330586850836659231834809672173219687860859802166137101014898624233937520993723343146273483297507025258849997007015925917378981399599418394694206409267997265009375750601415843286933493786417727408597441249966777686651021333711341685954536381420289723524375282568992298764042753853984947355281806357764224831287856327606883224229018879367900372491629476142902184249174652075000015506565139579657455397616793095232386067671818991975255791224085548034621416273295413980255753989782545390982667143575158156656438867783071767680109571898770395184444152326002298110144724897104631145415418499089110982298391009050704555145498316343484142526664781313567289849938640815155408410480267145874067533467593637079211089224763594525161515214028430715075050005122764282241077809569625519528485154321448866373344741703604858358066019487708307813006922557795038143409023902646457355760608807623439755368854784549766629424754831810172956236907895454254187465271794666736683292546831669595416827712479665588390004435301475304132371254064912007160652377534344853935089580324186813712156258010905853807702660935851348007879294251205032911835185691392332909561319975100244845144377078168888308494704328734171620810622902038991647618067808413079476637529761451145659569093994602443349388470738253646732449744529162884560800049324342140443386337940358588783584457192300049709310460900720805870536005254725008187055371941116212928414759898610555551378588134662386254014841955069041345908236351122343575280295618622836493532569081522357774697045486775054056892889620242009579898871649053612862450916760008131169734236429439852201598415650228148590149958447332640127138131310050522925987285976887277192625924834528437090008540309399311216682463977442930679511551038334515409234207225792192873864008528387290487822870229729898883616902995672281056978108584109481951529223814913144358200816470057590089235236221902688747803871100606350003539495331831701882616732283369395028214219499293555431530395458114504220630139918947297019391339301137928567746084844272538549818538812420313639388964078796047253564919124801476691638541340934653663284483352829577357486532937920893393376529640459628209224123526403744094562480613855460415156594082819926983325203107040585962834070634816120202160581907105773838763221668710246342892059456806166527688523159909387585067665641345958759583563300398219313045171367268801000278307141169530704840223816417661)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2357267557714295065875093495808,6302385000508270849463404524069876024520832593400009990147,51629137975059088218639879683142998198088191838753287027171544,169492148205331934383650076477307756770,6302385000508270849463404524069925597563202707874940592366,1328622551013761495000039131164962568806650,304677644092602646525288730,85080734143383199721626390246577938819,3464772798805475809081412323948587053572296317016993253938750565523901,3464772798805475803095101617441208700610003242211098005428050869494251,43402171584542712256866310296051924089341871252575090142418151106465178095,23860625808562266387623393864373626500647697464686152767177925388961498722340081705457,5823967228387742956392385834583372841267280695019356642076126991294965,1548275169568477194844392086344419326995448374250886989684539747288867112698695773673289032191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 531446824189289282651572794376888214621900184320911417652706260636655993278915005500298079915207850347879096749620219110265748654445081743445225424961242284661354374928827999117345701949164627319614367783157160845265755188616963170165148884308467611016507721260766091662416595151714698118362821381857765008852716690908858338848897861998745392254991530635452536029638092392099497531361234443997313342149611873146928630315460981193234191087479949709642451901360970910148848189372262432052966681568695462567244225191267234336672327797053024454945007737982340809372045502664269282164555368308327121137692481374507420467362328827439474889188131740926739519510433528220665292867814353942941739243800026320334150125032655088176552687366107606494653848157917227130428721197413803643140298867933461031463472663278725586598246529738102845904642469485374734227557808544640291272547911078289619375027897674974664481290510831898608152663313411463940541433715834568484925294175130442543919691054946113379457897610265763525848303217841346723596431157717419264569949832151033634143730112940489265730263967728974089828667514024847070301732528537641281867696120717765030566234937160189449743485178513316186116153210139681068735348324415957874895579595982655574604372783332793878519695925426363938821562997911048018333742087379541639165307093239913670575901588696660408150059816926391165501046437203918161388323064560268066064313426161199706267444418666914319840272049871923429188608262269490559114807521575705955772436574034751658917792012690408270998890200299997037302870639865531941705515941535595316636968419812798421733243076927269797517620149760194455897854214623798362192735382210610151925004324772246094727370672534431896801823661653431896880063520913003631437877892505296411974233080401854137508893582060566068511766819940504688974174385907245582596553880596232166384287039061912531629656904112177774478482400562368569272609602956807978150281861254151635513955967925223204308810807416822279421854894063057215246034441492259729461205715615823729984741772618596672454211868543815910002728458858783794957585620281030377046228873369142835282263751977953745991511206276553857458291783161883219488718472936610386472733421640916772947772118354343030515537713085896999393727109474675277524926706483960301052274481434193648867654446167668080639757603601284186638529195126103173588626126247355729477756812157272834228101007472265542432600108636161355648607296510662269696634658633454224968704676197319621831685561237765836812214056815948910744637262468870422770567332626819199107073577095371623620201418159480553905429503696161551916169622770119315402275246458269885216362211962523348638226222903800566050431271182709337815766751480759446939673358595930284575265762682443948338190220790131936863220845156617384230839865587795592)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [710933499559050653856492411444841018347211432687946688303340921544,1350402616338675437877422097699664854393559,3723878398533656460770491015968,10385831803403870842890248682513188,6302385006721080104814438437883666766176165706620143018889,1355848463680686177247943759721893822735246,355440572648317116497339279,19797969280834093634738913020617616,232137075798055372184134545,769334106507357281428638247567123538149515696630801298,19554303001731214255016497054393235,2387034944959824541289252135830,1399410588902951807642237178504277382931351,763344508180630834655385001966662034679285515376665517,232516966545944268058933082320516794111529474195044116510128622152425923290096,1904778989944388932141645384304322482683054717938627488288677650373629408562783218,419653081371777779720035166329579363772695792141285702373570978815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1648944921725394875409698431742495075615476557872761297632622284674658520293926081700596172190346036921566124632177078853309517119190864948889241430291169302138734744407361337941442568976191169371295243877755251445620639802509598469853725468914597862083949877970737367932437323919031535964504816037735516121764330504814414393146572485397148534404815647825618397014974125668763557000232032549907556802940123821707404362869352789099676685985829366612284789310889633891973233558557390689441035310951777886439385365906929014092692856614749478618506196673613670088155574122980975715157050992659880765582365260388145402140441063861671576818449769754108327750677474561543238432246979417469961826589491076989237138412310194055521915211382163010073533431168120027720315757126417913354627370266479827543233618110472655546717719301432314237744917175219755265739522051788602126614030340552621551700608837383668305187799110148668136848817866678750347608077969363492697944494775236016121503168890753588924557698921115343187839761785578885354006369076173755879333065847470996674918549367189398352941792570779887348960301382041182275324190587775775580985772411272107665890835883751170002903290394146780144628179288994879356081162381543911146667545010757657581208845804628241371365568730046499526387462168856341501870180002431275267545121321552663312021688832227212552651722784431617551272417996919009375465187004644411584525789230365066041009899896168861359302374423714951163845308458087240520504901091729031011128394931668152739439075679149768080761710186079046502853686510154812799057502804908812889642651384296147481761694376662416283052428234973420323478898510344695290268816608541653277470672223020522175325433059317521937397316173578902298512310072952804827313604262579501167236249539336784402559365899440252780893242674334470896413997575136762972687239728694641620515735365088500413060916060001449006950905654815788803399597260811109457192669208661151378567425556108980948651529726291461507498000490123446172568370914816216178450480828033412358574268148080748609260131860222615915993921431481565647507277418016128147447984566698556909506897129294821680752055831296674700918452817118395965787392682248484038677400170117513133116498683898141359740118149929457182547129930133927990434692809329470995254598958563620508917793913147351639935551847026105515367533370549039405216626214700514951938961960557855836754316023842776368246743285721099976279377740903996470724517350404867238049120965284827844554034530339484255511574224630121709108977227533509403645545711298772819816476133778814818975861182871063154546756977829945308707369706265160729775921599567312528400266733207250663760991834302133974135493918312479998250507788154284815805711653257158787038527644507036182520072702481569249062636964613217376)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [33945342142024709743759,32026880723170248696976,163512407106055497607063043837954630802,34535710009978527065300,6302385006721303286496977620473666188189112839399363454193,2476177509301538271429877998835,93912854798261386893084874440778991127441624147189,769334107131952377541372054114188480004318982958884121,769334106507526067464643871135772954376445952500049178,19960278077684648135623458087249179,279289906697023172663289117,3723878399419406447471489754404,36749283285416058594598,422944693210810380726040521415960883009160460372178900272411583789,3109856503562993133414639052079,253901431413351854534927665,30830530399284500837738257286866227,30992789678531565876401078630065460,10304702164989264791711600574506296,37339579100173347759418,696982703330798934589404045295049274860862,1045421876955287060257887169609598313637183,85080734143383199721572292067951682880,379621450331966111025308996,696982703574049205384822085774369082189131,2525623776427347999349089084750,257528799168047884085929295,37634745028553745442128,769333375756538618635797218253593736435678990132192593,680645160006038714742878394504207683462485,20689959497721183306338862059890006,93911471977828522657658934086607116760678440772951,232141652212086035491202392,276872350151616285113722211,232141652212138812049335652,232140471224095774313162085,19148496369050663838468216095909222,19067366733056565541563028217406823,19148496369051549282183754154386792,275659882268902548737271145,34535439787401395217770,27451890063096927397227,34535655960183509001580,19148496354543554003092665999435117,291379459914890260707157358,232140471224161745010828655,291386101679608872731813232,291379459914943037265290609,291379459914956231404823922,284125905177403645358384499,291386101247263308504245620,291386101787695263788705141,232141652103999644434310518,247858130048466844135073143,232136929016888057851684216,232141356775963674126198137,284125904961230863244600698,769333376514938183280771915021391087764245997360653691,232136929088963244075656572,232138700336664698196206973,276872349863381510915499390,166172485690399667443894345171471869311,166172891338591740477356867312026035584,19148496367843361548555433010406785,475136182460442759760323972,484807589017359793157973381,494478995574276826555622790,479971885738901276459148679,37192960029468032148872,160191121988450204275227535578297148809,146230658279074145205246684014941971852,152213238994951065304191844542431241613,34535601934582582519182,2268138293327772738289067763087,160191121988451413348621129185427334545,232141651671449567822751122,1901694740858520934814718502291,232140471224124361615484308,15578703138661774989383562587153813,17282514677053410013820765561300374,479971885738956260898907543,19797533475160657814053705651463576,160191121988442949982440111243145913753,18986355939303433889258554485253531,165507384894864844945265943636241458588,232135009168210983774365087,158193710270870712473374660628168713632,10973240797101630572086985925539460442811180449,1355848463355920025909220346241205811979682,27451890063097732703651,15578742756372318553752058379773348,160187552244745882390460400270497424805,18580588900150335834254720816784806,36602159508052907959720,20852832871399801743476239965889961,2466273990020272877568820815282,3109777922941762106782305297843,295009336624980509334480310,20528215254728510756178784722494906,127614488228432588200027145251523274171,473927257325489637652702652,479971886423562783526233533,493270070511390095652693438,478762960676014545556219327,470300479938712141333276096,475136183217170658032100801,18778272889674375294321554681001848232334665154,15577940457572337426774320805455299,3882412094814658515212719924676,127616192158830149749253019072460203462,127614975214273275823504801724095735239,9220067906450640319957992560607993920520423635627527284169,34535439787402737395146,152215023827184312238058231641702213068,1047162827238351768922333566655497187273346051452367342341231695158240858409806688763840964095]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15941854715098599817164650520590457023448959310201838391209455972795001829807866228375052500707395132225885726439787471704347681428711791892971005479221555623739043735967070012405527369942631243405471004357100683812809178535708323794584574829921877507918308023028289054834188293106250612104754572259798913532315826378232419162080634545368087738554687215820339750164281109642526143877014400674641149002842971267987621086395424325059904612030944299737232411953120100042748253463689876584170339330729372220959445835721045247376251375047695992169197622585477704520173494810474087430493330079361928998861001136756258529127178280614170598525668745435850980951803775681556798108796017070572336836143898636237757218599873225983537222900193198774067642253347326699410836356073359966580931124047963030806468828724154476084718481540743097466619389845530862360949492753782382401938723477490730118773919812159847445707090453962206970521250180158575035545086094100659669655286897022094282582251756993285674550064751234810322874104182078072359594677889098572108804744315910600461397953668585760225572571766130578836469471807879196569908694542136445157011718798577026572747401305692616207606581506917126694671786018684484837775906673971132228616726027350590816194221238959336052684979822136323973371618700147650105369503191074431674759204945932053663135302722257543819935490939841866400664590009514740182126117231923663456911032541380675226574384100126626724854615214099765226969954091270729487577085794158049404513976180763781923513153197595138548138370366023669315015212963391659563635113234237684406745998926316578956067619705915241905857110548262912628860502307745650608508122700259755898805966186077374388732100410969386158364573753698900851157796964670079211708839321578246819089394305496879083084973888617503842925652963286626738025057274561789992911193720383842002357343888705751004908906079605501214386080218431427727147036278639561957893203033190904691872932194888611891028461035725516312222163853795314184753599067983809281706287404623908117746437172720487212288261667566355061058881924094186668341538360651406534117168410553044639578749882168995061662162246510479952892414752521121564698353023980668959423524293322985573856405895623070308761436322835613327284389863581384044569115657402869391082589647032520982495356472997800065469560989209097163819014469208753410611182116847717827265642965247259064162270677409396379412910206957386846308301131728570538825986239619392757847288539760898971864468965759407199885270459814452766621998202154268166487634735742817454832281554158653803963381972887131412066393096127268583759416582987887454096436580328121455672963142339755343186579151226774160357200320049927506891507837159529711542733056181336378950796538833809620681376434187451776202057398152203762065525391035489084419706623772362069228193148744986252360541792775919676045888027729321700250748557903682166728606625758103329545939900545325734762030343465943546725466652805784332893393534639173246983650321986462119010603213338991439583205301990751523755757827780133673920551101413355969675984043237777679652842109814775068345377314768475393446467409485104407202852502685459966199495569664884138338627170811693669455152156441305813385886150764430431854595149488651118624528817547139135080057462361572283261969519078057063971069176595152)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769322778442393051635708454417981919009348498226030101,127614488287874265662590552745855297049,301057655846588688633407014,1377629194755591236724185251129220162790953,295012731564574978445977130,77103905656923706592079835640368342573,696982703574049205384822085774369082353198,4576211425201858097,154206026224086379454813632982305613367,2139382857244862179753859851833,3783299521305050683868794791493,170826001125357033774349873847696041612,19797889998264751588655474400470673,19797533476369583633666135802914455,2436561008569273250905637693084,769331915013300852377853889654338825621332614951773936,304677643065920479614215922,36749337333016076429047,2387027691404438459362821809912,33797732176031713470201,302267762221753456221333243,301058836402119036642305788,308303683645916501410686717,276871169560024179972155135,165507709661016183668679424319688812288,2505892905800091855576773011201,3763492480381408760679576807171,2505867515848834523959157991172,20203538195173783657722684865160965,1219699623861904832696300784993912408254214,19960010633063415109118804873717511,164842852383184686497463024529152026376,165507384894864844945265943631678056201,1339506933239945138193621799231560516806410,1293180502323685966724028569742294862394631146955384589,696981374102783355931824569079836967970574,2387036148129485328607315797776,34387865826016434923285,169492148215240293500552862530090837782,137389718092242484092017103567390354824718275880728,10304662544862787635142154567591706,2505894113692605609086530791195,127614163670274521694351237299176613661,31731660751601301825312,305895129976396709213677345,84415795418963151149918903067333928738,1361286997753602308588195939857310089750309,166173459632324532087068606813110806311,36602375933722696132393,232140471170105378160518955,2416750341606096287780224247597,34535655960184314308398,156867484329234935945426469988495009586,33945864616762796943159,276872350151616307126085453,3723869935610197326985517901646,36454369591613561251665,127613189896675646419822737164685420381,24339961197672090489566136931362656,2387028900330870629520073467748,6302382015757979307121614549012309439672646245677016164250,34536232493511633545115,160191040858812998741939433396422191011,2466254643222392087803586422692,232140471224124361615484838,10884075913310933051335554579268729427111323565,291386101481450489127511983,15578752659892632746753076316088241,305892768649011490688346035,2278051485786518513479669786548,305893211515041631793326005,2317690958323325861345359833014,2317700629729882789383269001143,2971186667128732985179490133944,2268163682245922360590442964921,162184396074659886977672723665241778107,301056475002731210129549245,18580796878912343854659841780230078,31436620992189586909119,160187552195221026231001738207953954754,1339493639824192166734984476549376546711491,18580588895314337353836856132773828,28383000808004362643810440736869660665651335167295422284148469736271652832,70159126324348779324917061170803514358843705173986,276875449727126210991499235,696981374102783342633197795423546388785124,253228319048638126180440218127293556713,696982703330789031069089762252850081867755,138848365228743457300734446538222026468492900607980,7284581670375215964406664492575228890605142471210255919450083814478369169080566002006805463948268012401534975]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 766069411164016081180278983830353369716021776855683338982456636417872912748089962458961584220730820308489351195520713133419817895321399631231316870886616815225773155133806420867902536413965385190612963991698916908094525005995277754512193666656417049242379505193812945704854199367148635250739461249085580360920266977042739638128533455505392268444760903159260082062477566571049338119351117765386868613509495275428499507924664932499270524266792594754284609322294154463525696669367815395693062518178525714142712612978980777423900686577255238726010749053142252631067426982457673574471270219214096747764671030111869635866976574163056368940344008413897801381125733862448188703134375415389056287413250926089006223322974683602512898718849193280887461751713684469208650048055432312016241488977043857266175223866660408517363916134235077518750946121811363581890645796961662815567514124938241638529685692400633653145628407648029942346579724536275627436683341122687937864546755332033044818478009945466909620049846103686688491502142995511221487276203484231838887748906074309496919857185894497466450293336512468433942802474413689661850992665855873172702485068178430881684243172489054223373438751318898084655391959327876748059265681206200632119173354768896156526797583982331207977579720212551511707341434460456343151672398775944829267800287532005910249510382994392443489597316569694266375009094356695676797487757473651837088740718842204421885295514581315519949674190956451229042432292626924361615424323017525165079877982399452291533793763052236696346864374036581777744011268041245105603117607618527731218767232113362172146141351957448887222889833433362053793322064130953712246372646016936945816810466009193264187600403571980623250538954239312932779374782161408624188502215682320052530330664948989952699752313826693419342758168835099103735273336623953238329628723187745890620464243064126232448649051200493995294088380074970477905345829881957428147919143819270678508978715679912342995588495394808201179595473344560504597612760840715855974049600026358674557711904635916742549241822424450344842398674054341315733844905223553791359041030780969333622560656735304095984891646120026562654209266745577355516651137927661715568835479661137385731202911095692984673012296828448052293334354695595049227720200590203182666888830192809933698082286254254483949018695725411771503026158141609825311819405893966265770759567372732035920891536398153275612903448779547084575649332248341612637789672229810902201471929703655298326932825458415436452842313935053647663216134819631133734690019185876771326479314573230390713396609530334829929609475113199460548919921241837581805620693900101190293512034905988497895917190597706342305161874705652289570797668568908082721491340734576300762746459390694060268334920917690720638835928545758589295693317314578820180831824814175108804409021780114924158278485465067571984060397118514366859492425551368979166260320306652394657365018321090980278530456315439849065353417266099519948705876517484290375353337909532350372501330265732382038544085718354404241362543957662980419914391275179055159350639330542235679786572724618061249020482699189614880310598576482533544397179460114577580127988408096643644930310552953978582245606249871517048318809064443595027704601414623735684300554796)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769324606746714630559669745297936479656644940699412760,252568897931919159744657111825641810206,18580588900150483408231524714162478,769322778442371272234510720896399421066353167947409713,36749301304219056875826,165507628323392960800502673745653901622,301056917940763960295827768,168167139366703314837716312158420085050,1901694740268315196471377930556,301056475002685020172200253,270832296386564773354940735,307103760558005563345086784,32470161148235592411460,302259497341767511475595595,297423793991242603572078925,28337495925805704816984,19797533475160510240076926719240539,1045417887567319762539197796972096222243166,152214456147506049216739146477110045035,19797533467904150984931189452056940,93912587189319004525607176018211116120799972731248,127621141819553427879112864575088109937,2268138293475400806665931467125,6302382017585882362294930942064119215099562433180892801398,3763492480381408793662777600381,15577900838656557824017485021882750,282921259470834682499705215,84416120086082918526285916394553649539,162181394238419629126885085028684278148,257529537037775644066326917,310731571484877536777742726,18661797771563159716468668592302472,85080734083962077393206224299293125003,487120977344787579702435439973084248720864523237089352500021864847,18580866228943609487494532235798928,15578703138660741899613860349225361,696981374021673524558879597248357961181588,18986445070986262760897520392874392,18580588898941410014648887735101858,19797969284462789176591503024597411,302259497323739918826580388,19797533475160214785946788879673765,132938378350958520846643255107402082728,2134500915769491979528246473447562137086378,2436545287220307378778097265067,252695752418821783437715885,310729210013405725803424174,310729209581060161575856559,310729210085463319841352112,19311191453972050033440985976940977,232139880567951265929505202,286549217142820971910408627,232139881108383221213964724,286545675367958819676498357,301056917940715560309369270,308311357635548745169906103,308311358410205264472975800,308311358338147670435047865,281713809678976314161244602,93912765595280592770413990523503157201418496911803,310731571556935130815670716,305893211082638871486278077,305893211514984435713845694,310731276336972357424916927,288967954225904319668955584,310729209274782401565829570,232139881108455801866955203,156864482245358307891485306070427380165,1399410589633207689896656520353733568113094,133602992210154540225401325360999573959,310731571484877536777742793,310731571484877536777742794,156864482255263037131804135680908863947,19148862845247819802993957906950604,156864482185931141376905152511509670349,133602992200267945315314745739281705422,6302385000508270849463404524069925597563202707874940594639,2287990064949570415098832366032,769334106730538963967820837566545551096648475851237841,310731571484877536777742802,170826001046105898422849701006118693331,310731571484877536777742804,156199868257370579195352232150768691669,158193710270861039590789947752322181590,286547593829342485469866455,154209028436700308670614851157288298968,162184396411409803908037656135575022041,19797919763232816989060345003780570,127620736111931769593753142673377602012,162184964348595311136460916043357891037,10527215014066758554417494817388586562129766878,286549217611371267902941663,1328618560327601152495490744129404183914976,170826487863568601207240266551954254305,18824344281917986357102609252231650,154206026224077914612532754993582057955,281713514260855157166189029,162184396411415850308185351516802001382,49419132249638497447973858191967192825593670649288651389807087,11151712107529240231471714259786037887571601907,1241477690801010670036599940033308003707380,1904778991159338956674384325771332363217567184411326329719908542554833140143532543]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 707180573590515266537131224580659046244039581511348676876617137467389370544213069855681416418104868243152892283865657761552328940646914041025558715577908682351895480949974943905400777795301547529078393232014611303398454530157293403878619381112086842700181427530142982521092899569299486581569790385050455715645917820206430683661072785649565192703041366391887874705711672592075855213855240293741910322590572240125243232713161279909838823717774112910854558762643620597475884449771404472159913099942706646783561155307228490069099341448343234940095156926900217171416002949628778971970719870421168720839302973646433386832314824477106252169396003360857611632048949629588759010114664195270138749743651641631300547569819089246457155862628622312067422655786960868423100295894554380876574617119474773093864495784252363820534024986437152815591466196470518987002804593184869777162267739432120913016953999476919561095409099090813346798137820637878327736641862123319934930931029391022233691500499032235986425350863849538030886889203540884815205857081828816003867382698490046269539187435115593675984383451316944476323708726150290906158765652822719085967417397234859641750352316897299191087154849607870223721242505511767176038325541136933727770116853833824654595931855895653437576385820691239376748025095274123926616851147081876373320059430070590733697787977664718099989652032004429587430481304690663979748741024732156390423587865011721261836179439421025170018699662835734672280825678693127521445858496086570984216732131207034958655577512253381508087094966718647429120590574990699139670635402833172435257866575384840807457274270469676833028684548213557602601341801688180116321559341108967635368959891145356323899535023848830983909812646624361497256614998276098018289939074766415076565479891368238562897227090099667644592723588166130015608078069939496124223169010093940105982716477081675748218646106421907686687710080925035637181023589738373394911500210597520488210555428084573128956315364656890394319069578988046624117510321740006246456889028373759451933562792275231768030834696547848370025188443264529173521622945233418066560972926802679030838048384079666631658789509565599561494651690987741757705647270470633035048443356835425875220691690059518062110778274490611895917778251905455936143606419511632435529204789804291068454475685485196383668898952037309644186429542315557782772338936068019523865290813964044726039007946432791851232623995267834582328490888312989961775471911501849743841635900459428441780091170939200824931983073319872986945713852149239222394860470399302671645971773806892274670729632127740965674478977624691359731711818792819750162572061312157354853417463832158621725532012087376167658264781335072780994645301994400611706039802615442200588996926627592774682206179675987121006259422973402438476762714555233845813490822995440508847918467793032926854634719843953706691870745958768941614514792636818637073456623086305149580323586010119399570143377022193900356482351106612018347809646190079755632558814620485367868339072348598429387632120228699927457524354411947063680992566731487483774777084223114590874189264858969556385593996959880328538731147333084313905295383780890947469276300508864836570390565075677247055884905115596952212294239606380668731539982161348695805)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93912854798261386892926418115750462452254536247899,1339504273648158446061820042954887212837468,757359658841918197076523031384262850048666953141627491,18824344281914887105900260024658538,2505867511863815318284283816565,162184964378319172034213272031303051896,1328619228187190665770298213200332681390715,297422760919493896913398397,2466208699023137791705431288449,156199868257376623824450305296642222722,18580796878912639056608216661502595,132938378350958520847093678841813543559,3109858921414632362676747086472,1176419675015573898698140611532091278483875709607029386,10385831779219303918521697246161547,152213888032053548373134585201239796366,8564166793419829234908506505076200004758907536,769331914254901285074260763722100060981647035606117140,769331914254901285074260763722100061143800814400056138,20203548103530539125043730776599373,51628990819569301835546997889953440251711993512600958514637812,422945697620602925013328016888617046104751625614883284417732553721,1219712916790592719588765359181603856690174,165508845783007851997408118318538173439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 24480483337712269919122054224428325780728734278828077343314318051903261404076092180951316202620664117583972266863652610591489911992882814889695178246127706468279167555564954274202969208219314997145729584972051983324938065528654588037084463849258505081051701549696732150545320847704891417897948419350598181104034182812371294362929759591563334485009560928835700363595814499936491780468333106512567929862086749735324637090263480843993444846860778887392084541816031619933038480442906390501486220428172368093130470604330280629352056293590075638833310106019516521437046476855469949269930736388838291644809607869310922343420020681308925442703828935142963144629038933707931675648758847216657844887631044841018740228961808113940719151188247753143097135587992024734468416223518721048145330106310561022107090520889862814528499841816678763091189705599564814878819502107518283713909681049119154741824388998395445939995016200291318279831157184919592193646059884118203669815553138707004913379277508435951478476969322816454936133858547862274619606228928558229910402280522226465785140103563082591945423010474094402289576352378234584177247449771821095643017516188294186482511397249393824042487505412716938733376909118100645124001852115025357060532620972866572420381723211741930412681392324609962219967930391728853329636817786340402201713975199607452476958236294909289115776548289560725164169016739877431925085395089342420591969852858357144534636241909462487463411598789339664381608774680357491502767520529995242784364651084681959670228953709008715217967475023819492484134206952719674278557027337074280018484538967535933919596469997430990211259386741673489615629616668564036353876006946915622926221118049289753224615892140490906701875144678670208094820660869043609189346761324819043092638044900007146451880123045800422822253748546027145719800046853746255175410143085510209788723743468940142652870860673992700226722649116811681489543811305768535225174465742397712717022666264128764971953495505469170758645919084673248874623520110103687915929553705371017442756566445870185335668216462494370306542743514115848635729142000477247153678610828813335344781413124938542792758908290349340432889543666172830198605645867929335421928676727974185042920068211861138237729342097152908936933624793827004781778758397973420144517547169961770750031491300167449375910601161348967269285248586507172103240857125734178913099669829578619016189474223343646036666768257035591805985088860161270313006932239084597121406490855574102189271651945857322621461426035574177018398876807455608121137366073514591782826944352160139345137961631057024301925400459001195727406696488207725174386362207937916441719148559626041856694360703618144842236208043999272986436712748097328790769183745567681076927549774425335284766234798976168095132655684036098907259753035376876167472762014337635677)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93912587189319004525666597134045417600298710346925,17282702857238008381442819311938736,15578742755162507074169944195607735,1045427857751051814536959989386905024507065,769334106507460733250195050950787986451819053003451788,6302385000509162928275995000022322607973536351487406255612,3437807917433047079545821227037535436684049668536618061392830633750015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 15732544762462045496188024706518943466643498007681003572487979543624458573081919753175452238207211125482753789347802415098992630067740963441447290603157320557912724676045248493821579600778893709806933568554057586909956241454948359213077422903308995926712021255046991286254442921864035436324538048163040203645937117990060048025455976552136344949759509316536090454501827724495182379554606064828167258603472563736411057813256640036624636071394951801322728354299931460238207135052900795940877738355738833370488721876812079512241182447127814142268695342951936901405256853928610636334469872569502550595665919213210303132256431296504498988035158539482307657918355967719799168589659020216032438747448841660010100625244209896337233587551589473203208383113563620873601726299034290755471754518711720172831881632208793752507687931088268133242264057187926278294132900953575861264627185935578326849817559223758277648688816430497336705980065638540170652316786529800799125340178338094999563122044347099517922147894720873219380650399043790004807463200550631797926682913149812051925253898566839376973323518962054437218934397213082166151301293992776732082243730861896859440628975635712345622280667030204680044890608313507296539271171828587314376296807235525842034412383405691193203932560072635599450721184466442630789268740213898344205886174251169429876844719056607438384413218652165292358910881006388924345060995349640265400808554195175154454210605565463431907680103864570783667875153659819044957372815410104276378593715924199875351662363129636123893935254516252376176861558546365153642453035688453530337668056215201734740784406037766042112050348021948527770617830737544224048331088648804197326629006461713282159483602127982552852963839007491446263437172257001620991432166884915356680123000694245222088833587330662685438859575312620090959555694143155952393123158907191159539005154186761849384851688953426553727893579563237649166138623586256407715781745431176953616313265266921084234366950716891817621490870421573806778382036790790925659946914427212180279989616155689372161135288632884924104433542297471735525171726176797214232162813706901810151259150772793734428365978611717817121968230152510671371411795368333451920351765268990727492413877273519008921319190814147883508911694488073567485154571081599153861705722686129503970504854845584648801671631690381055085776105205374634712539905178236075809173597183950856059772468309612289525252326823078533855309843295851432758909797244005180790320255094180555413668486043068403991704414180127640716009372148465048438111509933940047587714180289166397403703827423872545704380935865621290982243287000804461321601056383871156687274048855911253619354376116277845557027314744083058547142688789529056503826202666367249535311146051128897010498622650447234939041378329992005008419405372714578435155547905233768477382693269498)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93911471977831183060761842800958525593222338457168,93911471977828522495092648127651087164908690615889,324003336069832340022931026,430395450176852902573911639,20527828972701275448779930832219737,1361294310536137034913070859831979495009883,168166490329621388378151885226412879455,6302292200999905462145111825533794925368653164512679964290,6302292200999905331462057768541489021212168052689498680964,2109704938627686523795890646665,18580588900150040632295350819237515,769322778442371272233050347773923198423140681869307567,18580846423115005920092534415044272,33650320221073265667761,33502422112677936672434,93911471977831183060781687318287499731125140336307,769333010381129283249664564440608711649047211792019187,1377619888780258399086120058598471405416331,93911471977828522657658972779317110343490799022024,769324606746828971416643440792060189079833169372262389,15603934659713772774450683954009702888650423377857612090874091805962536664992781840383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11354825183748541996574278675519463810866249659028514879851323244459448880735992000766308742613431901183643662428794766855362599638830389492693787261171559125134203301463413438928566379497956437685227556392314915627134324289528963831286747754230126849636056901429412108222895221863296355876883288537467368784457904203637073964049783847863820965443317824716218909293476862266343039435475723001043875327424609671375208212695875912151615537292028093627886445425704016422281512494726231669037463540241025669511417097635573494566929215653417467811249532677578275951124646728245428307050268740563571782205863772838225812411417404109146283731136268867047159265101125809486919513863577285830284970655012612508945085847203738310214563463683843486324352568381678918747416341878816671322523229695461455244268495473040738046681365689685046096518154577148554292124079459419579032242671618543673002995519381722198143971714650521974542775617810130932727457236703500460288812467199296803644328992801615404940684823233108627218438968475792828082867494817236574800188865742704355664522851721490026965993315922556592424433484579508699309773796611681165840809506814242438559630943805504376963332869960023624225082757026180004303331224893432953063574800973479573285558744668555595772555420873222326929754585696105220424697651375826546987678752369536641233746821068301962200475667972866259473055252389579378099444518058263231441352924662629685798427724792233436171520798414483522431683357673207223863478338787448225689084424259950921965825875719852996156899607604740973270949691410487047399794098123120122168706602790880111808044225651234170914573069449509701144392185611346376689326203368282954809927002287185333832810882910060661844032019146762378702998657819435997961509396932440704369860892126192520862595548710882879764456001345261452182483342509251337875973731914908472674524377944534651841119194007549018313790130219636689580823201974884701603420373336871793340671168133719779235218501712625194782079397284174425740930231081668320384000807211617246817508745173304864199209726749100877857566434110981762771734456768189472277065785230790503273668031843924705920119674876766851655026718272461687708074364253369602100668145406470361796541024741496050492907224813351910865876453665341538798667226103095910268740453515185379233273388076980256317516245765775586082419380075518634818230531317340637277146595057843326988198590291450803442828595604576439200714384164581549245253779598107463909272210702065287401632656458782582134770447925642596068291725468687745161588756717266190897500865091242238150967929004559234101510673637110914034818583463584355762258070064620672610705702194737400027968023003995991549164770320541167072079274513705155018113442162024783438239076556422460033590359717231297756231954076537501025289255183487825119046274280)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11463802731668520812381985718477207129044168901,83086567383549647795743501768631693510,93911471977828522495270948977092247788694105108686,769322778442371256278663009971107612623666445613314260,31436639010990706176214,20528066682576998395573255190622423,260559193819518063907256649586739818712,3464761277863167521199261720885127631622629807656419152620954435072218,83086567591551385888401228096664121564,628634369274411299327673423363333910564321262467053596514028761310,36454225456618975277280,232141947287973219868356834,288961608239590436782485731,20284846157406093997267266570301669,769322778442371256279880103100133050606403928445563110,769322778442371256278662683153729348679516544224342247,769322778442371256279880103137613883301313721031078120,769322778442371256279880103140032325236353338086142185,769322778442371256278662683140429393578124375696584938,769322778442371256278663009971107612623666445613314283,769322778442371256278663010008590068830243898059010284,769322778442371256278663010008589478534433539353358573,460792904427648283027866485052114597158466227885754806871226102000,82964478827071372880185227823516647016260166644105754968699121,76737593905567785562460134687825752716197555305923289063239922,516740059376569288461135437243113453889617160244323176442512617715,3464721778320697842899374622589712281605895940626970538743524584370421,17282514684307407527166564025905401,152214456147506049216739146474962563322,2268138293475382792267421987067,2608796703083787543759013937473281097696529136383670484215038314083931791549051140,2268163684311957738618227798278,15578742755163392517975642207564042,303474916703537449356243211,6302292200999905331445443636142932605911886655620987629998,769322778442371256279880231903925723345533491208925616,163514841440921965260697907628930511281,1901697160481047595165291655603,310722272109943836916068788,93911471977828522495360060108181861719790872048118,19268889282048288268133677424581696008473063928,49821112004891133834878335438701368991019843834813902581936639]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59124220818764422820186106866743980668788783728125396723182856718234247326230391991758838266301242620102415942663091164459916417938549096702711529288507971327253043864005564248410501476863938193003292666354680254226059274502561935309252662218197381622582765401800852695360063258881607799935670313635261261406326633336372272245609727062304157430364061624150354287649077725415819162418348216226159443617383482832656400044872530934572676123201404168586819581298151515096820125587384737739427352726380070369080525238251932654277829882078709472277852682299542412456029498447212273574619517693023109569843651654430643678279787705683631186858381524169548420546115378518124096097363598083258538237422271929566288621544932543327394576985525003294506522078223084622165235110362889547604274538274404099742683176283938326250668491926527536727427946455772545014982857555755086636868002627418011986781639760376256818031024955903727983622164048907448324364213920297878038634312353731059100078425432103803461866050069369427066950165516857905144937939687083845765353002460041060478833954168397675057338596211690270864995563753204911335658223471031231833929182556911485468976810090568721592052307640734362059017097058975612642301985288163196536404638227361011453787463930397058575756363027172165540571246402061678683705289555170135711894428982337849725242234578588300199557420810244130395473828142121023016940333904203350852789013323770837607195483660237340551549917489601536944072069908482048356985029322257500392677460125615133493852256679110172594679342117571211139359497526372807578192471709917188151327197918614310694573447806031243855835693562779483289388976550729646533364080855318018995106062360164975176664560425242581386390571083328685871628595852564664118262527028849258331904850577027685123599719778386406576091935922334534383073451855762143202519860595026820432572333555742453977687257845466946848111566465280695406322570164610900616408297690704210748556255320441765711268719553337161951239900124995544264618387844828703469687964878351529429208434637958543450686598722130975407847417371186485520247523063768915102806587161295919769650432940401678222686555294444093417226531590705020062847871386549656748522455871865195501475837819493669216815323761743477016588011425139893273518886348794471713338897932994622912074270707389352147315581998463234523035272638923569865288999066912912219709978890949468808952895698510631476682397487996333929444792701135716731301942538248509512076026693884916588244945804148333761537911535279744768226660079300751539387667152139694182073431319890022634867447352457204196822736358901162875803606508819326562195517412330738476882544024208634963490996483081632624966215799023669500851480571403068355574631792674651227456050278940632716637096497477862619213649107247700818848091727112590897382822751864358924711319065059413166124480270522448445548123648565315628015208779483043718503255994681082382661035451609667145828841596664)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1399389981893129981979041409686812599661485]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 430 s17 12800 (Replay.Compact.unpack 430 12800 27435070900717482361724065404328720346941722822740703011019940207531922059248516171511633512695716473838405891411387452682252214514436272461812019764675450589687191684326742723390742240219496330130817656265423138705384066224046360168313929799560347979116076720565886457586237667888418887711726411515099213861358268471186591445362319484301531024529880094749448618892820766344496125745293669235454364228854716071084416426748671877661132250542177787568605689447267033848345770736414751375196230048286378367164814666252216487057929301990336975655878858642793054473422314371925961119248883080623020165890289239751605037428941304925304139178365027858921913350888208004807532808768174531001827662635754449802674046745137837315628719838689682347753354018201873316497474105695777885825886018625190000020765920900606614174400163100922661199433347752563489499388606532299023289976174668568019286967064396420409695507043927395449652076989805338432607564591063589360759930959647948329720508690704434039958435815273368227526990189930013794252410644309719305995968483213068589315804330182264606138046628299850941126219353272442480985544320385068347390375358695367737634116738390253461770177156383326562378663655615825014772148873817979340655485870326967669245725848395673350279042879550529148116208948918890197152645812285760886310060287555760643179928633775501020908494195372341866713115831901871393629087644283558409086997563231236601760401716575123468562665883908200017662729440242452044012439753089163179655746308192370281571181721439417340653050157498886486087583746171704228976122523586440971301593862052162609744766804819429602115287620611482537823763376480454855677407589497992959101712488549263825252570201232472738126789212567310571412991151033716862388605826119514683306262370213059177646468922849238035615791355571410601290926473879705685078096388488778271704986184259074505738781857843951304806517454112559594418280683369244201786506523860516926869704489824003794383984754010411151595093358968995813169935389087815459441869924489690954614043621324321306271009747655314489423909359196284686301957794576992233591549556171372501898635347537954933098462408369479432840788121005173420923837397195450081294174277172173251102986934377833877167802257083877660103148299484998937016144055055048060308624)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511939126372928624261415460529962661012197322260480 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13229
  rw [show get s18 13229 = 231584178501592337520581971511939126372928624261415460529962661012197322260480 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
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
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511939126372928624261415460529962661012197322260480 : Nat).testBit i → i=28 ∨ i=41 ∨ i=52 ∨ i=64 ∨ i=112 ∨ i=157 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511939126372928624261415460529962661012197322260480 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511939126372928624261415460529962661012197322260480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511939126372928624261415460529962661012197322260480 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=52 ∨ i.val=64 ∨ i.val=112 ∨ i.val=157 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
