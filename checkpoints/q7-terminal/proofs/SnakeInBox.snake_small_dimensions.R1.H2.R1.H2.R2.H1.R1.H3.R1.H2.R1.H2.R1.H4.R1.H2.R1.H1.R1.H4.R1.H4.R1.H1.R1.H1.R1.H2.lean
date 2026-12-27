import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 18143082831881) (.fork (leaf 44531361898505) (leaf 44532435656713)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46730922074131))) (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840616371454885892) (leaf 83418980840616371656237060))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074))) (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517546404981246148614)) (.fork (leaf 100615582834835) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (.fork (leaf 48930482233365) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (leaf 101715094462613))) (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119309428007063) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)))) (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52229017165839)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 52228882915343) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 86441664369572064459407374) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 54428711542787)))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274378863047984037892) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (leaf 25841275035683))) (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628003282983) (.fork (leaf 56628003266595) (leaf 88858040197222780681601030))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695749628042) (.fork (leaf 103915728511147) (leaf 130304007577771)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (.fork (leaf 130303739125901) (leaf 103915728511141)) (.fork (leaf 130304007577765) (.fork (leaf 130304812916909) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 25841409253391)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026049810471) (leaf 61026049810447)) (.fork (leaf 61026049777679) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 131403519221903))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))) (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622121) (leaf 62125695688745))) (.fork (.fork (leaf 62126769446959) (leaf 35737416572945)) (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849681) (leaf 8855301943827497287824))) (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 101716973625493) (leaf 134702591025317)))))) (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 101717107957911) (.fork (leaf 135802505339063) (leaf 101717107859607)))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 66524279021593) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 136901614297241) (leaf 136901614280857)))))) (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 32439015923739) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738222026805) (leaf 68723839311931)) (.fork (leaf 68723570860085) (leaf 68723839311925))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 103916399665325)) (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412)) (.fork (leaf 9298023808193998979228) (leaf 1564735))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 35737953509409))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 46734143692805) (leaf 55531042086981))) (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 6912925767) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 48933703852103) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128107668906183)))))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 59928820162635) (leaf 51132458688581)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 130306155323595) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 51133264076883)))) (.fork (.fork (leaf 51132995624981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (.fork (leaf 48934106488855) (leaf 52232641470535)) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))))) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 123709890928845)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 9298154428528259072156) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 122610245099679)))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051153))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332287299617))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345490593) (.fork (leaf 141302345474265) (leaf 141302345474257)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 141302345375905))) (.fork (.fork (leaf 8302034753247350751392) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))))) (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 61029808365639)) (.fork (leaf 56631493189671) (.fork (leaf 65428391780423) (leaf 61029808136231)))) (.fork (.fork (leaf 65427854647335) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 131407143526599)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 108807751456828358694338600)))))) (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 136904835899593)) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 9224444023324234498218)))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (.fork (leaf 68726792478821) (leaf 68727060930661)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (leaf 132507057873069))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695729)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320677))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 9298276040562678857908)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660084791) (leaf 113039213253971785714155574))))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315))))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 139105067229419)))))) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (.fork (leaf 9372081034554964132026) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727329366109) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224719085)) (.fork (leaf 141304224719037) (.fork (leaf 9335178535360133824700) (leaf 2089087)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358953199)) (.fork (leaf 141304358887647) (.fork (leaf 141304358756543) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506747171700928) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3293443) (leaf 3326211)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3391749)) (.fork (leaf 3416479) (leaf 3424517))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3178761))))) (.fork (.fork (.fork (leaf 3227913) (leaf 3326217)) (.fork (leaf 3178765) (leaf 3326221))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3457297)))))) (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3227925)) (.fork (leaf 3326229) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3522847) (.fork (leaf 3178789) (leaf 3227941)))) (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3326247)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (.fork (leaf 3359035) (leaf 3391803)))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3326269)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3227973)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3342663) (leaf 3424585)) (.fork (leaf 3539273) (.fork (leaf 3162443) (leaf 3195211)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3227987) (leaf 3277139))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3178841) (leaf 3227993)) (.fork (leaf 3178845) (.fork (leaf 3277149) (leaf 3211615)))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3228003) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3359079))))) (.fork (.fork (.fork (leaf 3424615) (leaf 3457383)) (.fork (leaf 3539303) (.fork (leaf 3309929) (leaf 3457387)))) (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3342703)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3424627) (.fork (leaf 3539315) (leaf 3211639))))) (.fork (.fork (.fork (leaf 3228023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138695) (leaf 1138823)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11543830572) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12483354682))))) (.fork (.fork (.fork (leaf 647175) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 11275427880) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12483387450) (.fork (leaf 1138767) (leaf 15301640203))))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 17046790270) (leaf 85771570872336)))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 136349106503696) (leaf 139647641436176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201194520) (.fork (leaf 125354526933016) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 92369446043676))) (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 98966515908636) (.fork (leaf 102265050841116) (leaf 10469629980)))))) (.fork (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 125354795368476) (leaf 136349911810076))) (.fork (.fork (leaf 138548935098396) (leaf 139648446742556)) (.fork (leaf 92369580261406) (.fork (leaf 95668115193886) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 139648580960286)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 125355600674856)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967589650476))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 98967723868206) (.fork (leaf 102266258800686) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 116560312827956) (.fork (leaf 125356405981236) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 125356808634426) (leaf 136351925076026))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 15301640271) (.fork (leaf 16912449615) (leaf 17046683727))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [1, 19, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 3, 15] (by decide)),⟨(m.upC 7 0 [6, 3, 39] (by decide)),(m.upC 7 0 [3, 15, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 24, 10] (by decide)),⟨(m.upC 26 1 [27, 30, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 58] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 62 0 [58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 1 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 1 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 2 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩,⟨(m.bitC 35 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 40 2 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 48 2 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 2 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 50 5 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.bitC 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 58 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,9395474434,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,151735020720145,46182978195474,81367350284307,81369497767956,151738241945621,151742536912918,310099059052567,327691245096984,362875617185817,433244361363482,327692318838811,362876690927644,433245435105309,362878838411294,433247582588959,433251877556256,59379265671203,59379802542116,332092513292325,340888606314534,464033908625447,340889143185448,464034445496361,393666775060522,464035519238187,85771840229420,94567933251629,94568470122542,217714846175279,367281180872752,376077273894961,376077810765874,499223113076787,499224186818612,23356280885,27651248182,27651706935,57720213561,62015180858,62015639611,62013018172,178140481753150,195732667797567,195734815412288,178140479787073,230921334984770,195732665831491,230917037920324,459649822396485,512426380529734,442056560644167,459649820430408,512430675628105,477242006474826,512426378563659,28725579852,398961164933269543421546574,58794086479,63089053776,55033827409,63089512530,63086891091,34536232497912903700565,178141555494998,204530908565591,239715280654424,204529834561625,239718501879898,459650896138331,521224621297756,486039175204957,521223547293790,521227842523231,21745864801,25503961187,29798928485,21206896743,408630210234900743977504872,32174977212080062009449,195736426352746,208931102888043,261707661021292,195736424386669,208930565886062,261709271634031,208930563919984,477245765030001,490439906529394,472846644777075,490439904563316,543216462696565,208932176760950,204533591281783,208931637792888,486042933760121,486042931925114,490440980271227,490440978436220,481642737930365,552013629591678,427975384820241810414702719,34536448719079703908480,244119770468481,244119233466498,226525971714179,261713567125636,244119231500421,261711417544838,525629111111815,512434432610440,525628574109833,508035312357514,543222907768971,525628572143756,244120844341389,239722258862222,244120305373327,525630184984720,525629647851665,525629646016658,31947657363,33021399188,31410196629,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26577834142,26576785567,22281818272,3664450022650534889795930886305,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,274910391472306,266113224183987,266113223659700,266113222611125,274909317206198,274909316681911,274909315633336,257312835670201,257312834621626,257308539654331,547622564827324,547622564303037,547622563254462,556418657849535,556418657325248,556418656276673,538822176313538,538822175264963,538817880297668,279308438048965,266113761120454,266113760596167,279307900653768,279307900129481,279307899080906,261707123101899,560817778692300,547623101763789,547623101239502,547623100190927,560817241297104,560817240772817,560817239724242,543220758712531,543216463745236,279309511921877,274910927491286,274910926442711,279308974526680,279308974002393,279308972953818,270508584964315,270504289997020,556420268658909,556420268134622,556420267086047,560818315170016,560818314645729,560818313597154,552017925607651,552013630640356,30507002302834934255472677865918695,379611858025047785011482857,18986355933254229854498149997875436,33649887875507965694190,295012731564574974149791984,2525699939344351588941450088690,25962752021863400147132925538177267,27451673835331179581686,295005647204103767823323385,3367337155829698736959615799546,25962752021863695240977312612389115,311907879299243541086212349,23909610725211147211006,2416152832,4026765570,6174249219,10469216516,36780085510,38390698248,40538181898,44833149196,3490025742,4026896656,7248122130,11543089428,37853958422,38390829336,41612054810,45907022108,129756600832285,116561923903774,116561923379487,129757137703200,129756063437089,129756062912802,402469848453411,411265941475620,398071264547109,398071264022822,411266478346535,402469311058216,402469310533929,411265404080426,391706724463775440139620651,391704363136410020340699436,391706724319651455163306285,31289353326164871090478,33650536567599693697327,33650680691583862575408,394124871286943072905269553,33945864629959086248242,191337842970931,200133935993140,186939257491765,472847183614262,481643276636471,468448598135096,481643813507385,472846644646202,481642737668411,226526510551356,235322603573565,222127925072190,508035851194687,516831944216896,503637265715521,516832481087810,25962752060549764190503219527389508,2525699939344351588937154498885,2476167837747515523381427867976,2525699946428766109927489311049,110874169674,379619974628471217820340557,257527913381994995692802383,111947714896,110337102163,111947911508,110876397909,3733767402735228284338795843926,20203726429766389912307142815322460,295012141304800008190693725,461828554846755158853521759,473913975381508598435877216,2476177510334555939557612818785,494455678061052546466845027,2060145022143449308805405741412,2476152119350389026202514690405,2476177510334592010144664064358,113021456743,116243075432,301056917940763964056211818,36750364204313750999406,461828554846805749273661808,85080409585223917500413821525277938033,278084965896596592349352307,33650536567599694778740,3060342529211794655077981491573,85080896343200216257398988732896514425,110339330426,102823137659,102286266748,113023684989,110874038654,2436495720376259463441191375231,297423793991242605182685568,28042366043830084112770,229723062631056051436032387,102284431748,3773395991840173693419877044613,696981374102783336584288512231770890441094,110337495431,696979375635865440794415236090395668844937,66464969889521584183671066191439466893,478750269027835068952154510,308304126367774272855937424,2198811231504886504404969623953,113022505362,27747218134252147839380,3783299521305122794240196153749,8600633083084024076584563507335578,470287788290532664729211292,105505984925,470277161668759962972721566,67797605706495997883648211980384342434,301055294375075096216506789,3070244840157428127491185906086,24015571433298488652639064568369576,111948763563,28883300220580992939598538756723117,301056475002715806500065711,25475914766627096899847914416869808,3050424501049752422387882791345,102286004659,106577957300,111950074293,4129922732009881355041239863734,3793203041324257920268678074807,102284038584,3773381483992414502928971338169,3783299521305122734857978089915,3525797111177821447951515521468,37634727005355653271997,4169529558678970041954773569983,114095002048,203122561411852428332896705,2228539926482603772240298643906,284125610047548079492993476,3723878399419406515654096589253,308303240906033340366393799,10385831768338971542009828030419401,1881880445346907620353327534538,696982703330274003277621201394617241899469,302259054529800367040696782,34536232493505190302160,3050428136091370625695795515857,2466237713242430244858865783250,2436495720376259463441191571923,2466273982050450724810612576724,36749283289814641971671,302259202175839138057359833,308303093296051949375623643,37634654943360616010204,114094805469,101209903582,696981374102783336584288512231770889916896,3763492480381408740881655828961,302266581756288516842918370,3525793483219698919142050632163,36602664210315653419493,25151356598886822673028004585443814,29856974740725743986936139547644391,29856974740725743986936144111047144,2357267558304590876233798455785,308312391481982579375968746,86177976811,301058836456188620449812973,84416119848346442007584596206913098226,24989077542822864908519858592584179,70456386216624323759461067773664432631,30506011840789780536712606355067384,372358007887384040822149626,115170382331,461828554846790351815905789,106577367550,75975725567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 294001486552733602351552473696823294383946870412518739464832053009800489844058470884217035396418244864893193612084485912523051604457436936111864440981616768306216750102949852527978643432593181948547738696459247062939306242788437974956052640818175585129710307006483305907870147189436256992031977178030334095073600017502535342283173583051439951527818341163488604012527604576034503978110899723129448804488017205476243275436852394037208779157350933286624836988475305906262880530000994331532339860105435204466594648906381040307175786749247896056444345064769912952185771111811692172112260900427929683182552022027548001531403941051276986159235486376127550154905250638743138035415472780404024952862010335206012993994292320996527903937900828217782380459287743991210554226759057023702598881158640980189306125712511574045184168462342555050968054002515894746765077984540175211799103441290842097494770181520265907111608618472585851383532018902282532267530197753358967623219542670282324810780091910212947644130308238348931109095909904796756899779718249699922681382561259720575823900633900496349085549798517667088679540270596746370689988070921167983606393254893054303406091743494354295432606692745055681648318480028225970777922553947647471314397016121704451269760071558312838463770229854735769487203894876420505088653576362974481783194032618712829803942296961740081771787901755426483114794757683990898917832842998721264609408561376427872606673213374150829932743562128562767338880093603820558514087944056943813430841124073203903856019545217579694327319228693121070705656371339103244165101802067438490887016947068285350871219046135051162427413132806146365108817138105497479764815313484327989133305752444596365413910687388677313806343182449531973200631598646671249269430452655377798233128237071953020042592123830748396207883975498114890344484356712839539360535668144668351172604144305115592403087123037265306539388843827588828813124323654470114376709465940573539746429988624474432335710700801223743920235351002270997992253524915405543646116486427328205363673270922563349082897403674085572579087810711076792296934822872739800162154566559822713461635366403615668398862421987334666048051695651821123756644068263799288904138240857065652965557365244748853596595474386162506753488599528955061255214783649453083605759917299544807092500451836007065433502929897462260129748429188400180605245676815957708052134051951318769938786184016492302191748914340461881187620967524784908139508618474851949860358386379751007449524793568589699856158707490193827157484208163537544132540430010432235932995641745280847328489534005567908844858854211250205510771887539267845462976905866104745870013979388702348132326013709631008918788055416345896624787883467440684853710143446539048706388741644832334444915127264134083447671555325318440981290742102577851107570619555672584737322516921216026354575627914486501351886166316138282289837358917807679105131833601820732189254693855113355362677110461586487383542748134549303687263215566802988533858852938198048142119303045258401643432341571565692583032252393444690192397514761388202515420542567677000804972485828182673713807109619248543610949776800519888827251309406485614565185567804830261818263160830277042798407454155018869992060218112682776081103095946266165454100787029589425454868315202804784148917697356928786178206132780570253559404771877514292419125595315274490493859252357323263298818976762625633076273368379203779756158832161643926979589861172899850399789738138515032673385820365395520530625520379139262076588148765494159167217020870706806027478726462671502623539463091159627618723423078467549203233711667379173523567668105039832254511174984958926082999125093586521248804449458492431967708589602494748887454834205247168295477940351608144597272947555746203907929569635230005897532505643515738783403032919811305172410374349541597910150030537169111005184911375865676972584970478519480535870505961920797413044941893618760371504063912441873951859769468144720097257119802346358270149407869480520392378840397238093069595748317242055567191894764949244831098366225032980787570455370668807543548622473970684279141930285751779673986631065678187024512651308511304422396789167067945461338535685870335763376281728467213060276910376220365526929928231473503094104136894889586201125655310526180194927147369615149622842860914468052657156118576715490757328807582631547879645820349017225042523915794076428344922262501409232281669226987522)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [59818018515166774244110451217749119489,24177890131257704209623073411109379,30992789678531565876414272769593860,30992789678531565930457468298039813,479948568225676996370371080,3733781910583041524623105069578,30506011848043778176238361639555595,70452816175774495827795735522111001102,101210690063,479958604479581744309408273,70457359891139638563532955323616924180,110873776661,696975387951878086046353748768250269405718,116242682391,3773381483992360453135567295000,3119763659362643182769737044505,1938453072505124126963317885607733932200474,696982703574227489305465605738508566008349,10304662541229516724192954207572516,30506011848043778176258150432543270,461828407164757958756635179,302259497341767518455140908,24502240263406274219370601326875181,3783299521304960605267365433904,114097164850,4209150892753042071183292895795,29856974740725743986936139279012405,37635771961429442105911,2436488466673677722497690833471,696978715322273227601225813210044405649984,303466651661380148934578756,3733781919733707576651456385605,3723878398533908723922275439175,3723878398533908688737902826057,116242879052,3763492480676610742045980365389,22068380834827200363113491885986382,3783299521305122741453168022097,2436495720376259463445486867026,115169989203,84567298644,2436488466673677724694029636182,102821302871,301049685988345562901713497,2292419178002394448254877134422637060821600,3763492480381300654491941311076,30506011840789780536712618435154533,162184964378319173067663356096038965862,113021063783,86177518184,3763492480381408776077034001001,374776154674522877107835499,36749337333016075899502,1709744115144786616921276141870430174122611,3050424501787622185336264856180,33650104151658132509302,305885979580639835958940279,305885979562621034839183992,114094019193,4080405121582948001594859852410,305894981663805400258056827,113020539516,110873252477,295005647186089369313841792,302259497341767517918794370,2476107384224474260752938898051,305885979634683029876970117,696982702843971547809695795325185538790022,109799772807,461828554846790343225610888,2416716485041508486718147039881,4169536812676645655884194386571,696967412583903376551116235834102146798221,3723878399419406482655862362766,25151356598887265412911167240442511,372366714822651027402134161,3733781910583041515824864039570,295005647150053944082469524,2466273982050450731412783043221,116241765014,67797605706496000835523644320311874202,305895129976429694563029660,34831632655246777520798,3050424501049698372594478256800,111949288097,2466271563903663596975080739490,276877368242553078756577958,3070233959382329738058779628199,297428516934256594264887977,696981374102783355927101626065837685215915,83086648750900355681845256572353122989,374784271350003903954096815,84415795448678549124482310457865507505,361484464525216039005655735,70456386216624325530816945786311742136,9317956058027188911068416241286539404453251273538647954108,32470161148251430589118,84415795448678549124518348053125010112,454574999821002989960434371,379620269776376397172642500,36602447773617727247046,299836625972093283296219847,3783299521304906568672933286600,26043881735241000870702729293337295,10304662526724178028491843487175376,696981374102783361978372380764608531010258,116241961683,3763492480381354750475570647772,114096771805,696978714916565619247766071659951260046047,2436495720376259463439580762848,19959772940113096557003625862894306,188614860271684261275112165,33649779844097590301415,36601258895891119215337,20284846164662158320711406885868268,23909718829193849737966,696981373615926245292694270235690526577391,4540129834176254705,23909772878986988360434,32321614270791040504564,3783299521305050712447506158325,295009779797257605867541238,37191554706249824998136,32026394321216353145594,37486702611429177889532,470287197922664710911759102,459410703171527897864082176,30506011840789780536690616122512133,3773396000105323967916474635014,85080896402675740690495677771059335945,374785156793719442012574475,2466254643221347166923028042508,2515784337298990773598057009934,2377097571032919136386000229135,2377133843235266624492458087184,301058983453555100071367441,278084522940441686430323474,2466258271770738283597288837907,2278072040624018564600384328468,3763492480381408751883483222808,32174472690159508329241,30108185147923100734234,32173968282603196322587,32174472685761461818140,27451601799733551108893,34535655966782998516510,33945143970446965805855,34535439789602838221600,29517817271173190390561,31583672463447323906850,29517817253581004346147,30107896891158669955876,308303831273912288226480935,319167042423477280056841000,355432160788891122726409001,360275538129065881879253802,360275537912893099765469995,340930363327552033328272172,442485446296811935570006829,336094070185619924984599342,319167042135229309839872815,319167042423459685991584560,324003336069812544786797361,355439244482743809409618738,355439244482730615270085427,423142632912737698656752436,423138205676134613663028021,308303831273901293110203192,2317670402008572980256427610937,406213243949297436000260922,324003336069812545592398651,297422908529495076428682044,297423793973223807016080190,1267801729533547841065361478463,1257893369531489613829794566976,30911660032861337989466484223644481,493256788495342665231176514,4278446517043463291804777190211,493257378863210619048629060,483583611051007752809288517,4278463445251997265129083441990,4278468282136083506145896502087,3882332305563242233866923742024,4090296559280619463344416559946,4209138803052015969734732485452,4209143638755366494641562391374,4129850183324784999436325655376,113023030097,4169464264581917168233097630547,4169507793586349827613654258517,4169524721794883800937960510295,105504936792,475112864947218479671546714,475123491568991181428036444,106577564509,106578482014,106578547551,106579530592,106580185953,479956833592163865285170019,479959195063670864927069029,3931849907134657444862888711015,484794898125908214825685865,108725244778,108725637995,489619974782594029768020845,489630601404366731524510575,109799379824,109799248753,109798790002,109798921075,109798986612,109799183221,109799707510,109799904119,109800493944,282920816586768161509872505,282920816586768159362388858,282920816586768155604292475,282920816586783554941096828,282920816586768157751776125,282920816586768158288647038,282920816586801147127141247,282920816586768127417881472,282920816586768156141163393,282920816586768141108777858,2317687329479129040465861415811,2317699420803900954982858232708,2515777080644479486748745667461,2317687329479345213251196425094,2317687329479237126858528920455,2456355958758781233551977091976,2317687329478804772491765748618,34536232493501968683915,30255578934535570723724,34682797512225863111565,4863988760683451280,4863953572553266067,4863988756925354902,25680714368654209061785,23319495072034088424348,25680678313468911031199,32470161148247404024737,454574852247070182097589155,295012731618629172310709156,1723408403692193909041206793128,24795342688717003559853,295012731618624756815860657,2416697142818690463010056737714,285340734711818994744169395,388084079742198385351594932,3819512132756706231,2416739461273719756116578145208,3733781919733761615448401384377,18662045397050225903738977455575994,2317670402008627025684533744571,26043881732822558899625518589285308,308312981777792936201655229,3169321156518168458377012188094,30831778316589461103425851427263425,2525699944067294602927847084994,155537688445777277235920120474265064388,25962752021863400147115333083206597,460619628919076135833965510,302267467019816075650634696,32174472685761461916617,1377629194593401295419422526826369738511309,2416735833167915194939288753102,268409573888093161519682512,156867889997223168094090569998993855442,63810651965122397204138449283530167254,2476164203885642158507327034327,2525624985795799388758018593754,1703601363063627824642283934686,224883226236867782588109791,210376116185319447156626400,308313128739110827594748898,308312391481982578569745379,2476167837747515523384649094116,37635879973039207879654,2436525944407211570107343934439,2278068413256263875169782469608,264782796933714012697236458,308303831273901288814613483,170825595427642525089939519466132607980,11107099725437737976165628399232131088874607600,696981374102783355927101626065837685740529,287752387290192794472387570,218840368692951995351569396,2228558066273847025726294823925,696982703574217583366856799374141487027192,277154422952952319775224271699651990524,67134046473138351511050577483606922238,1851340786573205404646491088290316892640255]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4512879756111355841811215381653489424203280395403137499306846274550899151599998335442303142915223923909704733346738197757734102086745623202836367755434894094361819703337249193997666577694991565736207825772806024870764497974609074590886291349121567901740996677066672028294099205947660577026106468017858974126004245369555369796539350211894212456278780904680862505579260079369623998103104969677739519664378626231017405910392644611840018182173212145115545175155995038225427381110492625492521349519584582387404747050791303746814870675299621999963804721327082929843119099468782060271973668580307309344815328134918464621138762799576648197297070266051782401885557817999560690918170407351556156425527250683373483929716529729745266421947318543220361845011842124884390276531439759296540883881117594761586506916310761936277780849915760038693035049223075184843397957683145089145075278286841736878957766234656200729477045816630676885819837479231694926338822232759997397269167891055333853651410039133723221271719838172514456024421544344789881161588698824515825725848851116384371685002611442086235490128060237528648359276436585230372857118267499951959925028737860933170334594263501695724996343464519855929717739915413053518624999532352366840152040655093243744638922406330439611523754794064902395669456048122391683712310135337246164905726126275640443472389323768641736233734843679374943068474071218802253324855180791264047851780098247895677315880303508596266666297856970893852576410975385623240261689063424487897192710867362324587761367977541653680143803062709066692093438087279232285906688672125431517484511694168719725892881141331164858210343900090175815213809877086587450358860486712713375937706852392349812746445948899272262611596710378524017716234197517687530437760221713911491243374303217439469894394010840346656475907520276131696472211592583109586988004989892659674380894775979380735491031406624846428858148412031449569066151855225921179342769570719087153476889575819519843578464980370804032823905357787423765063576690330750840147425784968608406160536793335578181288381796551923684142990892591353863509493787887125085694104424768655075173566813492041945162064673484817203462060786388981528702561982874463175596642548980004098316150864464096240318814282786586073781136065546658984992310902545317292455282656326163339547142411822975121608962960010378597734441333697917163359773820184826258811573550179864077015507035394008893563888484919834477611500433568067556694989518563958813262040184288566953431528535363691797750395407503752108796765714252423567907694146719925758552753567593171344441142986534629748758942829517879785407877775836330079276460354766146335708339577561575685962612799980137463433406909851221069600091696518662394483528759885119597543979596355129505764689850014706978780027943033669228994326578977799333890734963099993004673571737095797210026252305095556406870307992724925924161402383768525672806497328433236758147912400977538563437499206157147240681453947442475897671599447564261868936486198262327359597520903403974250680066919620440512707811392529824251913400909660365359800684721841427239873267607833758860622291400899212026419526283109839548104256345188160650941663185708126739581401077541892749268974322926216401007836900408524946825972756245358071183011219580770390360021336537511282093850174300050174733864696015132650225798729129939451203917983181223487519953103235249673845369765320324390449923979122363102370581331659075239073121219087872863273174148878021910337145871065240074671094623554767938541387007032026690149282494837576703488802993325273117663701628906294516080817398346140092504268493788848075029555436299023531538218209188889785060063307006442273767082558644638157271686047452471513467454408301595268372076499512621939417523365922022859957836753697779438061633868457664981068028884430936533321544700294513233509849283830732547276067610234064130773886627696160612988925537328941123534360453891992528386400804710697591528124384105213118660247123797115662152413867680171196936700087208479915295354382010916720200532981)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [85080409565402373451361176314947867661,3723869935315049428410483610638,696978715322273223973710376501422668944400,469073843767443327503438865,102285612050,277153449228916991009379161167478526996,31583672470044662273048,224883226236858984347603993,84416120135610193865603353880189965338,1753134683179671445427266130974,4159633292952730481638818845727,244588337076039802588686110220977738784,279289906678997778231399458,1812561850579875405708351378472,36601637270827585770538,37191933081186291553324,163513705180270131314024230653755331629,32173968282603196486703,36306615475246240863281,286549955535098258517791795,3060328028448395935792596390965,1377619889186025468461773416197887034790968,3109858921414632362678089487417,3169340504202357646005953631291,304672329250560599309292604,26043881727984345999176293940335682,19148892559436573398894741836928067,470287197976725500236960837,357857391305911442713318471,22392978635996709780170508754621514,4040787420632753455921579234380,9612937585880030404177053209725538007038655396531092526163,117291216067217618419757989511375169434893341103207,83086567542033778560863185592665511019,10304662541231287863867394925827183,3733781917667456045622029194352,10304662541231287863851998541517940,696982703330828670540887690939094566999158,287759176754980183470412920,4107742508908418169,213351479155282403243602101392794981499,85080896432399607344587011642351162495,45677323562231731524274072920384882694458347558016,295012731672674566862410884,2228558065830944903022669632646,32911838036754411623559,25475914766627096899847911732515976,276877220776704463463421068,1388516896887678726222996641882120607732880,299849025210844260129281169,20365995605281247586097345128961173,1350403942564537833399225782042702287705250,276876482852898336196400300,144902403591351316127886677234905126070,15172846946064592977805315045987513,1350403944430539332438731522341208832808124,24096770406033785638477357816878273,143572851136438699122156981934696305858,1285060426603059688524797302272658282255558,696978714185903634628921937929201616295111,27451889966313866499273,34831632655242214118603,275662537915365662125954252,25962752096817538851017280992875729,35126023839124121130215,32764840562511371801836,297428959638095568348845295,696982703574217583366856150860193460917488,10304662541236600580203819610641650,46773628212527706754082531005969578700744889144564,1372184672503439754331684607323863545419004,286547741313379242513241348,11240887867063642683024572968393409881541842182,555397985947615214664174516283795818288391,85080409585228759254296400410623382796,295010370201167567220512013,696981374102832883207163850541287111136534,696978715322273238481558189741706977776920,3109856503562993133419739551001,10225193418219527299371861103900852836386578946086748230957,28042438110221288936755,1361287663909043520254777381361671472125237,2357263929903800535059519706423,1372175367907459352772892260992396011902264,227305653569584767202825530,2476166622032429292946103637308,19229992473987034926570454651901246,1361289658887129437629985866436475190383938,1285060426603059688532028570113119282402627,696981374102783355926363648201103472465220,85080734133492979066594167933251491148,19230042004891512724025267222091085,19959772940112653781115855713047886,2416720116099134423836301366607,3060342538067312797528396535120,85080734113695610434880810926969328978,259947093583189105867265364,30992789678531565876414268742538581,3050424501049752422387882267991,256315296249730074923406680,279812392097367020205815428716748772697,291386101481408735602808155,20690514167402745472228194331530588,34481304692310739782954165007095134,30506001937269466199600823354561887,301058541308287839143499105,34536448719079704204642,691536856231969060364920366684918390986084,1782829525577892162237975369061,20528284585413125631712929906562406,461828407020607583086941543,273244834714925284021343592,168167626213903181131345639724951934315,4050661917871631396599383659885,3050424501049698372587767829870,388084079850297963568534895,24989077562165678022353925388408176,37634727000958949561714,195869006944570802757834099,3423140386208716149,37193104124854432077176,10142403264407387126731452154418553,167502849877453740868260321308180288895,25962742176372263129399068762051969,85080571794990405781694210867874370950,10323273131373531958878941419881065943535282471914682127757,2278081712620871291992487630222,261155133526676654541411728,222466703393909317098968466,31288920883831541241236,304676020545159103629890966,2515784337298990635059591910807,23909772878988867474840,493260478438632557954405786,32617663014660034663835,35273309543754053522844,3723877189608053051911195858334,3525804365175551058874964514209,34535439789602838320546,30506011840789780536712614946051491,36602447894566155883942,275661653210269060995618216,275659882106665202764092842,374183153098463745821511475211967241250153042697917870,92813516974379221219096159470279250677432029418983,3109856504005751019983640270312,696981374102832885625458337764288428250601,37634781048553328580074,68333364549086597339184438522281510098195159324141,208709485208534957697089971417544201715,2525628612425774347648218928631,116931505591666296659632953100700989978071298610687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1261860222744646150614180834581601601843071874979522339444493550948864754460567533119552773674389947480779152869868458894769765127260723760392455519738276572889888679816050817751462939450841436092670136617808248742559218924972893587298116800243958285853675450630604376122697769837150689112389152328645283927700377932625975292177334747505772178757677137505008944703978574137936102156628886142884327544228594399617540596977256939392130884177228166810501179593612995472133348783462149072979826316352147033050962249562363464301741538534067220122701400844149920395024644174885002856689986663157692217394354430200923042123698771872790590714625747628668993326498264557475558911521572471177519402669966814606163468854059930124857443346789491845663962496179587100869348027273130890305181028372241440537927053943293353946099996983114403605929715328297754139570253431375996326808017480823036602499178189313339789096354383405554644424324714054544471623393336007871639609584841614137430050136268012454883137638921726925923750122108869283290163804647654502789170110364537638215437556412286032096160280173653415729008193052090780723618093890114317537079539580849912429459773825804343596626228836360470394111399898175649145347368656086416274997959855965554083289979955729250787237890492624897118708583925309017738052976043132851749271435604213438390855943748903910915775516949863776913674875761413500529455609005863840265563297198620431685843447776505870912436777459961828627263336815152762256840976860944764820668995040336957488153950628458461640046119933918073908447614980657772549743745932044444861283922312086244609179902094230515786339298694748613855710109418798511578721469108090650066815905031981939042014070531834222905285544195518288783587358992686213452386592662048729242010322572963570621191558026212768393859129253591314547810824853960537921329559262639886544703863974680219537273761280380115052011066714269372908553859995330016698416820747769439376530012690276728064378129310403221352658598173104413984615553574942260429341526371907724429977385550033769819590122267841641343109931509989784578282741067875858561498013182730759443903181016090436873150547263557274716112409753226103267240931087141993706143834093111125292787263751135241763707873987739155385016804149118434358691509213163967154141788777375580613511088216927814695591295263894050099368418830799431256216825846891572375599573565091641825005729889841406682895656372430795260479344669152302395188913029328628886019603320400574849606055236614354468100412213169242257697449808070518634881936230857842316308344707711171010677237224912176070745462696862941838618817232924046988805249333088896252170349315347766727910053192363681558708009354432612453018590793102434856465284610923041201666314459915113740731599431175588394043892621521536407713144591729129828412630113148220032027120085732397326657786883168250943633896965986727407979646103068121393733944645166630153924652915495097931181872569847948976328525049155905319869296414676216092151866407376266148092700952668192263627711262709534483542721956700221092758092979972534315740472217452622064931684006125650191647169484663810365955331048853406300038968687773833201743629863144789525221893794747923181806667563863061963112946479604603278299802163813593354828121225964883075367463213150779960554330897639275745805818303778875999658500813324144590012856386238230290152920310120572851919076760380584011589256435598409993195767982743979836736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3050435381382074904257051629075,36749337333015270102548,166173297343337141783408318214428038680,164838876416803102332665157564029081324,3423138174298003181,93911516530310284244472263129515240952177911273203,1604558906218305766707298178805,217632328424945755207800567,10304682343441378528099473394308860,23909790886787887798013,44214974365898902536844484252674918008472383723263,305892768721132856131065601,2416735833167915194939288622850,44214974365894249751705042562472903095274088568581,4120019202840080170391631828742,1355848464654430051047490533063173717497607,3050387024349290319090063021832,203121970107112593835693833,36306507388855183972111,166173459731331928607828339608989144850,297423794045288006176937747,90473404180,19310735829168727630717462821410581,302264220284781517201020694,2228552017807249618943145875225,272040631477986096472168222,2466202654393805274084086126368,25680714304861597832994,2248773312146818621128288048869790425093932,275661653210286653181663022,218841106670827709916256049,209168962189961583211583282,16950254236503935526301952709224730419492755251,3070166259093691409269766526772,1252388661319736990660199938213512211207991,295005647204103770776639288,295010370201167567222085433,383170293290662524400346080925110632539191517112375126,36749301299813494134616,284125314881608709078587225,257528356446190115056555866,33797732162838648166239,85080896432399606901774991719746803555,3723878398533872664338930374501,20609315192253432851066100273518439,459410703171492704633395049,203122561970193216125671275,25962752021863400147132925269546860,25962128094038823589387852846208877,3723878398533602450560311924590,281709381649664939238496112,149555675508627120747522684244203804531,196734181740043683186037375757038950260,217629079942488143663765367,33832128924828120125821589575047032,90989450219101622767189100175044505970136272738173,1260165177169609706096111527340017896493736958324053887,3644650234838800546445638768513,2505894110002662211405961107330,2545513031981398008878019090310,11374741344232818468497021371723740561235908491,36601078573765005842317,2525669721363427097910100858766,308312391481989175639512975,475123491568997776618755986,3723878398533818590357076350868,37192869922289237235608,3644784427818549221708359276441,45677323562220431382320058271890768614548440291243,10142403264407387631154403240318895,2931567749578026543114636859313,20284826335851861729320266833139636,85080734083975374691255843334925359029,30506001937269170547213320898516918,22717170333583424771511195684870072,9244743501107886287295524361774664081632241755830385645500,3882326258719940343936451811262,32616690140372225660864,30698553024673011177411,290177469963009358474123206,33945143977044304172999,163513705180270131314024230651876186057,37488324131594596030413,221259843537527143557633998,4594082886394812367,3927605124642084816,35126834603619243169745,31436639006588096059348,37340461887071689807829,228514579046659712009246678,1604558904890050121407663052759,37634745028553745962968,301056326888280691521787868,308308554216915279507199965,308303831273890294772242398,272039746358481350119561183,272040041236183747312162784,459410703171527889005484003,308312390563164690628417508,264782796915679820830971877,454574999820965605759784934,411053227052551430178740201,2951402603913293970901254084586,2436495720228649453464509323243,4209143639198070324804252407788,1257893376615922043660958734321,2525696320241621097392370751474,3723877189607999037300553324531,3783298311641415384663353432052,165508034338067274143234313648702625781,3723878398533908750318340184054,3763488853161210071018967537655,10304702129925102784113584255571960,8600633083084024112648552952436729,20852654580225308662357477175203834,10304702164991035805239073043879931,1355839158841326757917769421841600353277948,29856964834787577992600490628913149,7789386226204146541703005213366270,1312287004208619690570958978635682527713279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 96322172288980594824293365069445744711228117038524074245858212114854829366376575252424392822289483768526059232051483519682939018324550596447862511505058564925648885337862992014468135934093185613051603903181382437566100282992718184898842848996816861511710555973562128927038524440531222825670421290706356115164777187034069214983344284339530465863513833092204000550861475242878728508156037752101999282666245723082564598408697944282441037037945543827262330970262379987411617262974939435084786661301636574146966967610986237044327482631506565725138525510981712886813933682607197780965533721140248884883827805622287143062192273269415745223863656296891448725923736118176037358942976762543458130094158051807377297573083226282888794421167221813222350262355073785099880604059116163770378020789098674027305009549678434910581815158984419517140971602595645567921924785831388511827212514026481306113825342651061820345318568630050051268599363333895154674917165920673585956134870348025078296627126937528920618191630164308817630396777293891531814322283669723553430932509530034614528695921038152649744225876050327516076802171234228526504777828245840223024802425068362954439715821293830669358512983556552712668067958071984813533335780226730884386766211439937143925198799206153378709743971213410065499204124357149849684226071337064724195446298545977059464004545631411258403007013614952683239879115553849450199429553563865945400185617165292238230592622104137745506871259266992559153158102193459298271354094696736951877309839668221954228767820421509446585176505453466068731667823612377557772251799672013529483117829385772275512999714451587714357242391845819217880764990824407040926261607446343338443215628949456714698289327724055420700301503065396535193735944375286416924609725825016746357968082480470826515198976176283466408386815224545724455243233051683632681588369019808529657889627116962371430955121788466008434822746038285718868310900556948190034128521700279753589525719184308925691579086844747997506346931772037458189745596870467193565278377162024384341201431790677765880955147128757008191920783356462458510825591868316704302187867682147007832574719931161632031926729120476701376228785732145924699153557163055321453521005135249386416176699471641334819871999090745903290297786263112472743858441785013176226794373557290862419642896865304155280139046132354784626359521932902227813754513103404896775314903790176624452216715029578385511191278450785745106100892150265376861510397831212486656706432968407803125981902964385661031802286338026145348378446314545737701577461151166924015980167054276857408902318916869582834451094183994243964211993175851145586018541759354111803624854259597875561734160809834207350973183254862853023326613397485804508266907957247805172111385929137966864894766946440382335497934248217769659610515385826271657014685906075566933755537169743518687211308079747929244173449415150719431182771895804001097241559179416367691161819771219801410329232415994145072270699676055537818145666839242945812758218208923757153057003659510163947339362681922562196584957770268728141551068793435591453881070230819566949070217302621378766768612605344404849172104644053250956759743238834396346641592278246611336513105930619655022328341585895878135516508556899637726870547256588071680282439284387760432036484974077727708678884180849345576)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10304702164991478743359784409110528,10385792185696870026159227760056321,10142403264408420234480365308221442,10385831800987052239343518724790275,20284846158609854566378692655388676,1388518230010332960713868449284855203502085,10304702164991035931339861804750854,10385792185695836269885367168309256,19960169089388443691848181800867849,85080409535713576568276696927619389450,83086648750910034172654521025814075404,166172810535768285987940306368754325517,80427868191265308566993721445680715791,169496691514600756586147933799960254480,84416120006802767036113277992681084945,85080733846238899944036504130804291610,490041835666744533217854950847330830719004,5575817938813371564616359048522071755047770142,1137445807864647083870656279453923267145172274601891871,1248192555934793988723529972610682611881254232887859232,60664682252001687756168255950697324383790985523155014730848298,305890702577699229794441259,305892915610443749014706220,226095842306254599969642541,2337478649939951478593531975726,305886274782577213576648752,2228535090779325331316591237170,1383067065512405376094352912951174004348980,2228558066273847025726026192949,696978714916070380360382073191302124804162,305886274782577214113617987,2060143812922481788996877981928,308312981777799533271423209,51628402230522437117182806996391900995112837962485291494938859,2060180080992452322434877004013,2228560484568226127152182827247,1743228743095197694121862142193,37488323869906533652724,37488251812312495724790,461847149182795861154797816,10259567950086677973673731844618918189907974394,165507709779868097517980824092900464896,3773395998924552176819246733569,2139382856949714265776266057987,1143453312262792521811033493504168905630055892122343689,10259567954076958505603397218032326321330067723,272038565226472660842092812,249913362864872139486688504369450326285,10304702164991035156725125017770254,2515784337299044816793585457423,2505874764828293120124231489809,6302295194155258683162528946890924102709323580002615957778,430393531643407235837729044,305894244640800547561445654,379621450422038109479049498,25680462072496139049244,461828554846755158048348446,1328615239042711351136616988286623524198689,3783299521305050719057461844259,217629670238307300341061927,36601583168240442186026,299849025319003227543574827,83085918465290621703733542857626163501,379621450331966117467986222,2436525943521749829174854392111,276871169560024181851691312,305885389230764286928853298,165508034357877941549259241934612732211,295005647258153567937763636,85080409416844729344488270072202434871,631635859755516942799583328910709858900280,383169560621908991149091840032848311675872798493055290,37634727007558166059323,3050424501787622185336264333629,36601582976923270945087,299838396859524362634795328,36601583203424814274882,3819448340680710468,2047303560868891409645643513775436011084103,307100808070002313457342793,37486918810581583501644,25680894418060366616910,2003751402991008639111279139738506539571536,26566049797667009370449,307100808394204299137096018,14848496748621188207568290476595539,20203696714369596246749858442811734,696967412583903371714232239643079863736666,308312981777786339131890011,2139381647728746745968543930717,2832519253416520878227651762527,5709671387402847277358333035455413774404753762,696982702843971547809843369277776825293159,18498547963760391418614599689312617,494463942418609938515958122,3050356800613450073411470661996,3050424501049698372592063322478,25151445730569651220407800007072111,301050276284162521898817904,2238421687165529787589800860018,2416716485631804297076852038003,1388511583788788598091681290216610053626230,2476107384224474260752938998135,296214573077765996479420793,3842681952546502449131768650106,1339504275108472122020302664357401525590395,11106805688902250863211567413479196059434359167,10385851610444942238925406371912064,85080895838114635599865763428180498818,2495904748870627799805664827781,24015492190628864643013307981306247,473913089847716669783808392,1295943477572828310987885690176498383591819,2525699946428766116524559079821,2347411190672011249870581930382,305885979634683029877070223,1350403942564537833399225782042700404726265,163513705180270131314024237252435712507,10304583293725960377582953639680510,6302379014562538321665332648005617660654651597011532257791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 879924697215598300495816767534298635500889370670054972711310172881939495699687677040875187488949304840403132267342766808897721593099520362423840899717793878603240071269290818630879923809367131450466364293880759297949979958716417960701968887412532226812375121048949248346167645535024087716900834082061618429475286719993719719831430658422725257158143343439435120087771302717110878347037190309737835240326869737780780437684037196983270253941449723320966027805297007268979938242817165288389046218597618614982258727065982002658037898850772253466630799897318601901484634028648154646491067115729437922520314617604856947743789506650672590298631141776811643275807068928821243374077841492632682704353476184018502377169822859002848976147817916456141682453175679896844105652273598189972544351158530325151235346858800819176896629493052635085399090753713225282945188262444952955131940401844922925122739941125907623621069111662546111487595776368161984757948648707084772238390377771840543074547760214348444228925617135594310127427583620495890179082648207143367737787543021791498528308124723800606052483493692882977088982404262627181053363150321225424727026163453408255944758336089861774055718500709914447902616714750210518037687154095892808773916989371680143377836423494234951017655614713928650986538592876298363894351742987151225519296709248995772672024521449639904437491226460417741467853406457038728121141794448940273418121439310220842552596170407784834141221208683633034942425533027580925988300296022156595543753779377871906132321635604061462217994050539040967045623175817696370500406817552194769007609730342565787571137217991170127320261759487494691281308137166268216411559462799394562884128603701976280555565190594764423731246283285516854311514591780549619872130391234821055276787639442845612452150771112464899320280681088655980037290163400382044790675439026509114040847995492143349350746049652616117051833836721506098220303223767398884560578658268876259655998262434150178711672104501773515981496234876955446366635220315791055193157760299901535023590112495257970138764493370944036623383044280343238257984326347489150420426137003377171019453260376144110589882363168924879246314162890706569652652642134851909535359170866391922136122868388709653910579636664362976016420260354568117124086558985892323480347775801268645709625805536158045699251136304091963147459405721784480762559255661563616085161863135289235125260170494182608743655869055246086513959010471082594691914216500830499779716181107934104540674976047504630615161741341061355256826901403569534364848230224668119995247163370815149724082819106293435058657197418138028922680113990555017908267532625185222625569095904103050613946086398117517236779089805171332828419431602965425446801978884457390624978797767607233186318024378133826387552649065106178645833701555426168897611977357689420486532195792687145386175431153855904704221872462921795707924403705568486007607761210943476627688160356994099129478837925357193743580245030830784401795536729881883330334667203633884772013103689420132049084150206077014836031084714238689486192084876708763902467872059955921859094662684170329730392778284841756742987505104185475781621327238848365275797552375595323675923089947943763956723110828667489566020564636384432609170553677199190880375854773586074065760579441061765182591514856813293395551738085621974292654084606)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [302259202175839142352951809,769323143416350849191553087659994385396130499013777922,224886916450593578097121796,14686178061553964918808936002230792,2416697142818690463012472658447,307093872184388361979370070,36601366995458328402523,3050406367162404153156858845788,383170292933779820497694561782765244086701916571966064,27389445893480060909144339426238488235380178401903787493740263501106289306,5149955419768603067422090406034060829540010251736688938873738835991204,24795018356958080572071,1355806588373904636289139329727618647726760,301049538324314381729176233,29856974723800339592247008747100843,3437801323762922980910928693978067664709500434269493247899649499601592,3050406367162458202950262364865,299840169602456078488607426,3644650234838854613822638234368,849415240650838179300410996046792847661826,134471443490243762224105332146567265596027457280772,165508034338052766885824985508929739527,23193337304016792900956573905762999785639190186829533663580675942116644011061413813010,3525789855851890215112350800661,769333376291936169831567207198122523248919312788757270,11330085400677624840964939062950091456837983001,605605137627333441331759074113301608635609162546789520916630870810,295010370147117773816503068,37339579100177643248413,4209143639198070324807473797918,307088411101245885639858975,191033303629931729860303649,86238766766022806636503361471516809559723524102949,28042221911050895465256,13203337079074303982707580187319912801902926633,30107896902154591836970,2436495720228649482054496197422,284124281611710407660215088,168167138960651728249619930630592469881,2456268905473147156973986552702,1350402613011954167763103355187189065227140,6302379018583987346835913586694175248084591955901930150818,78429725772089539681106878219762539428,849412585440368900802466848523251121003429,3892272080959114297225393609638,3852657999701982128428621634471,4011114324730510803615709535144,4040824896299801541337764731817,3921982652528405034947448806314,3971500254099820245943413775275,4011114335356952414740185750444,3852658010328423739553097849773,3892272091585555908349869824942,4050728405987642972412481510319,3931886162216246466022165584816,10225277227665946044080553315873211386386178031136381541297,57004139701066619050608292713352076936820346264499,57004139673844027181508324834983559838341248785332,33102437573460959558703639044168629,1260175407993308677785321352192424036260568144772537271,849415244220879029128342661379044401093560,33183567182852490835319899040193465,57003961191643238010352852157888464634633917701050,57003961191643238578319788124891663138177543248828,466977911762006476343781212309861290228713744289110973,3892272091585555914945060543422,849415245194553544443146553105021904559039,3825492040294549252986834525848096832944912040492215245760,57004139701066617671196433091980367623533566827458,3825492039561880499453583271607204570624048721773595925443,295009779797226828402891717,2436487257009934314915255262150,56377825827973983312839,51629113491054146572705990888636027020427968415850293185354697,1882545099890147479618855348682572689175964115290766673475581195872528037885909986,310731275904547630506449891,15603934659713662359928217939123672022359495500300394862568828761211412649039679593471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1326860830269234313420036196647042652834988707063785964835160981402912401683290020144318092592589529999721004060054769987458306783509835113347032970548816833676273315402532778075336716105613701657389510000384879348645045009346283728922884404681816937692190939006137394511483829812785348858106769545990760711053611965240504285567194926825715544497755396659061509153198623603444716780331116503058333056017981979872249296149927376965364306933098831930385681157545010869713577353801223602135950083420228917874305375735354798854661479558191262115641751094023641450287239746373763178423520745894612276402872957922704226185317962956534608153764312109289859895137190906261973569326338423048408986824737855101250037039513423526363512239300707846586868951330586453392712097428433210974676883866962997803783936782461374316163734725924263496566608086978360226626265954785237863632999796661630542544129029764978701037181764450641336633640094422726800564122331354283068231819519555948552949204946613090680780048336403620967085380897447563090655815853992047635749344883707121565327156152236817936128545943125853757839368604790843283982245829989457517128459122212752121700272841625964293281470485823662145941973162147221230255933875979987264641678674737591234143777800940131393814313424741173356194115709879715783720004004315523842549981015565886547567613247189869896866171500706191218690204132348087258082342793208790976478765119336819060340070018714546452889544733470324396037381682399629327069676886491251631548696846110419635105986919212450504968205040679684206881783331646568958066354834597836578739822132923931648333656811877786489063545202337575898677831699573047863171274228461139566450050632745434392079074984473397271186638837936017167838569050504191062106198133547698956620559054172095790900815597736719518667155848468779715764906901820571297469002616218004897139319076363739395330721680893370482969832396497575591829005393418761429548155714101014576957528179634862398488914474696237075154701763214459639549693753566996418486729415813231374544827577860834406608011655412973642254565562088449042041852262662191795991335185032149866247381554212333398629884476275202009603475848716656090087241509669798593384926414472069124001635279730233432375456512204433997248891289952831938806215771194071327110437624845212395505238728256699335414840881839581484515672516446547992184123624872620436214010924274296837139349919247768023996671631948253606948893452553389385145534464408179255449713249328892805946502826274718838857206600469097720214247761551077718083805698190571480960582840364027794064198889532795136487108625482440642666798555240147623979575489202029090848841153669296573568858024040816848790833634678269203262734822677367952506031139712368888032111538699805613537956848850113663889568567586557039548503484693065244826506271589262482625107592909281448289483750563810490846600244654357010820723723679316863861227546416794675650667859913250529605155735098896514005164639138147200428751850824820453581565173835438595845567728276940293372865311941231355256963148840520333225369184027284679357985170254452059514913171440445)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [299840317266700586930936912,295005647258153567938288721,218841106670827722264288339,37634654943360616012884,6958387899927501728364678680454292187407129686,20528254813193571655256284063374428,93912765660636739481323150658826324301973092703326,308312980876996044913450080,6958491356401762521767549457091928376370994273,25962752079892577376419072032873570,25962752096824622490822376517246052,2466273990020326920764349258855,140914070745162288867055418536844500072,849411252804551926388766871377462176128106,18012919148377662056769283984923759,513810151120622790387407984,365111831775401148487539826,37635321559668350360691,1388477019642038132337647077142758773628025,11374730451209068443040179237335901094324182145,308310915688428876219194498,6958513147102858770824996467109382280234343565,93911516530308289428496964592666305450986051607695,763340852017741208692573301430893179861155747516521616,11062411080211254139451560693650012557232643226,257528946742000473761553563,29856974723800339718382989396679836,31436566948994058132640,696981374102753636903678039636835883293858,165508034338052759654557145047929592999,90989450219105611668418170602738304879617486232745,85080734054256348316244412332999449773,6958513141783106814530312307369740347872844974,3464741531004225896120068955904028460117761424923782836801364015586480,696981374102545643634264981916586035649713,516750301938973870806373122228389244585609308168749500632597208253,85080734054256347578266549797810117826,33102437573462435370328911288081603,696981374102753636903678039636835883818180,229721881895335532666100934,849427873185061764154382066808130265226441,297428959638095574791593164,57004139701066618401293831212092886942837085773021,742391689912451192778623852084330568079823140996127967,37635645818847963880676,51227231821504994472279038114323837340656133404860016363445486,85080734133499023252970383310095785221,1350391977565127657387536545228105565740296,2525695111019770718121760627977,20284291498607521620078488072297740,2228560480287986919146734951694,83313354901973247203941081332659798296185346596146,232516966532475813457586801023953258793563716964376570039380069923318005636588,763345238886848009710675065644520805650752544067526125,3437807917432850890179919999200885938843801954970139474310966788627953,257880373337925898881779911219030531570,37193103907133142900212,24015571433298488652639065106161141,1604558906218305786498507480566,3712378257693740669682720136527689639974981468867356690021160001909133190666592109761236925970500387527301089675626880511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1723331199048935060639163677338836743788073202040579538423691144077053515477388448818008365801346060654820737257184273071244461251024699318276050250817168546545274802813773087888674168268508562602100921414754012334644960700086267697497172021893360507468713999321094805787338788418075343520500456937543597643229782701191739132001065876854566683305093733871330190253823166779399884676356686835264126709052455962442613121321339876590102773525187412100573267173255915738416362238366663103737808938766606820522130571453370426683091911036476577624632052870403430454610399594435531450313682916182834783506326083139284768690628380296049276415179889597805384382007609550907889051217157478613015409361177358323890716532237107647388376592736832582932536212338964110185308208474781285182968260577940310011908580724994306647191027066157358087173513337738311035304479167165193600580755518135900450533069028102601957563545864777714083509191268715902014091749584924669765567891032206468989608053528685048587446112203379131059464242000561483520614799824234678997753938989823288936174244108618267504075563241677114116457804188663266160036072555347825016791705875238065820719392482679346200297752772914179088122539170802257877752149087556481350613720882269935002423160452804056812278403636517530561227544366207681930275068402548274114970609885298096005815356931470023904309089402009336258792989200929582849268149953380795939934380082063200029462459131246709839850544883547815297233700126822586511516020988687777897293498348635641935482117321032266237423675528255591466470412003482849037737354045038105521813788324125310498643923795740173679733830479581586473622593445840706836190465817575593559185710315447430849998425045812554343097547002728486212130050461416921707546278898757354670077832800933348359879959844098017047878000498740251512271663089868763314046783479931424077820590047018222596738190019668084217841604483435959977642079161438983153590173591569932136366561552242751018056589344425071607017879599057304412300818712698868764007500234131647517355700155765682855779047327201552812553482166984469099324325218231539845479394236692151896773499382602022852058648285706143028331636265402283275030389922203484480499325598788490918141286057227534572005380018921826051631106286413599798942834857857785269747819520550642954061198447258204171739752113314900090644952794233855883148425681695768127288841791261533758474849806700259751788264557149471755101876363679476173687830184453848644975792537924715104695071490789932265559322011294887638298651296013167635385833231413750695899838136701821132423784810812602194113635653131162231272880374512749130108414446124239370416518807866600190374770930170063750316940958982372544281808894727435304192269071712618822106599209319575069125632842215476977207905262073760200145525695351100705505057062325550307988370900934865702973637780968047006488401247384569191631069494770754239062340120110659350521897807048349281356364308354320622957036600869459644026267702648749891983033893056748935337236183042837185512422088876619640866864)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93181167353740784086669453788118599968757421842053,28383418766171363947459326296869294283000382114216062931070575325337230984,63076143708250651719283838688208835711772078276356589123477133,383169562540034442997635304044225006188547660059254461,3763492480381408787072150281918,3931886165906009633920026550157,29856974723799454256633254908501972,232516966532475813457586801023953258793563716964525180873419154823836943130581,2545513034047433151599574294486,85080734143412216745436372754590998489,11062411080211254139453978545289241812091936731,6081624809159203954824961484552653075230741427348235493348,218841106616764723178119141,1889954889418132228290643603429276263810292984896996729192254125220083115651899391]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 319879208673243383877707153771925719167302688543780421710062277329726264784328739478825178136093792065727207048645393717536332105802726810248881008457803445750621048548008063982232185721168920389847078990937880437238268436159887989544300077293197149859365736117450570945391456929618052601699631789749135597245135656164215648348531349826255589916371051908468097646978513912575291655909937243298538179820075213955754556220469518989798426255794268310618904627184273255814475275148725883295925259128748573359581245967126596724890033333107751386000200057569418254371802077318588512375560576532662591792385560517421075519906223912546774913761382659567608256862472934421111897646029845977881866494630338587388125133708911573789492094856646994144574143437564514975716563088704900400648702105796163624718778153473087188056389435610628940277534018922624352016315316819206059251579093789243195654272009837600872656048799668628059464201976322768630004232704401897470691743383108724443632658002669191317279834285783104459435733674311182861791890481764336339488616892908316333827141740708403767551041466720357958267208967749257969798108486671196986506953112117996273678673082477041065917098273721372585885243885633514957937574821124954910730123593940844990908875813599945683041044320296106303060037490136035850088310490473175156512414322311824641464455417343332576920543335602458879661421932930299390655312920882311893830136586063345700708821611282945677609032068111538114795690560707520360966561554586416361981137421856914520315287478489544899443082323912239194984312564417649170883330012747226675150415296499203129548097750570025717419768993414979798739222905690326259967286753248239423785066373178774747070934216299375280425723342903906396070058799947490790975995983896552187014687035289304663653754777257873442384083129344995478555850161988655184930860103481081591497106147230632792890551461480933161243758233210509989029945328327203587785069002061228063768129856923115249196996824892486301065020291994999756538126632117837169272364488410599739432723216694510979107957850721422184061544068687656110968959991078898364351364038841133253188249876087791871283622894170317682741962838787549162343214368369278045772000586738111897349433262697025392431748999971851249769631410243233450077777523122216367091724606457444059225293220067119000578407660639992872335539966610138480118060067986254603040421560486591034504063372761244189835708897753138146540298197193992355596712667858473370625476948059042550699523963289728504493275171549179674751645250910453110676124840089810554945720224631845352766966601395739683716076191370983956287481610111713613450444315188302700294176578763369075195715770653921534610470291388127010584077049122108165288919693377911430018769552075521174657229305371981499075002914705710989771518745431064560303088287222756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [301050571432067696150814737,31338430788106637799865831270583525347967152234863884853518375,308311210656097713647493290,1034566075889628501795970673167860230922501,304675872881044339707126026,224886768786349069925392652,26566338219360332325134,304674101705382887438459152,1742361375101885261485782379924036588151058,51629137972070318842196368308340050649349690710034448269582611,169496042437884194769226519765201068313,985572726456086715787134918044562719809819,17282643431280419404746526927560989,1018245151160466645008904729610899029893406,102283649311,3644649027684030510063299109152,2816347679948924691173279688731645052700164224108686883765913473492538623748088101,745385576194875056501696617860861653152293105684914474,24015492136224988880823779756384556,85080734143402544896157597950016790862,11107056167300605583810063925434330035618980176,10385831793732464303987615941828945,3525793483219698919139366248787,36749301304219057398100,15416453767772203485967539201745240,209168962190062738281341273,51628966332569741862644232173473009814721125411252763706138971,51024549875715815503196960611938961775794436364896171572732280,6106198637265413188200092856970141577132712704968496128390,3464748115232804167404858245881361120686052967397420609788015343968678,93912007375382378262793769382049709374119038820788,51628770161163869014454755205700429560181298846742020000457141,466979008825039997430227379110580629348896693356274102,127827007803204159524749305650695514963223191377699778135832083732684225354085073356202457,11107023497531598332150001229825344920154415578,232515310059414583209005861967148414849468935227265079043085033268757350195706,395290008000126463145096347878887612182754197365374165765128260144371733253108530620978595030786769825079206104408575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2470281156586601689073459951164837066483903696853520744238258379289205251177645336942644163667576255952001848840757995608943062349243059085458370459495502556232355049100885282969624247836253269167973634080257100887358249144781176071869613322726674813230243125396479095084714781667077686565614288928564676742164765257385290656748356694658206020267793193619421688601359295334431411534261423246839401724808299979966430543907161524335777101106229157029440325378405128969875959957007984016168863476492910198592580062562897835040846577481240535511581019375042936172105951732282350379383546033930811108924152155331466671532861370979733554689034342872864740669571321306327029182755754735838164483780325605955928445170794169933441638597833094206388630979721532406442695299240774286003412772124071992482820751243869871162684849960205597568162924949878084432882427783731790708789221998604401735739889571332660522551822743906553350188110099635870341323681967153469043360707207110699772051816276944305159888460446260762991484046808689529135282716053922797931880362802641730875585231795268772901395269831699141937691541525936324963701762243956871278309742926901992130914578062376813343716728043084470702403141170119045027863452050227207182431346144566774445922298042079157811609685865003016545514042244173398334757230398072019141538982743376604662910912171513761905000088305798435129451714353585489310715340316609321743343706341642033012982038245857483118907274097052048062645628154464965326367988597299903124854313923300287129815620017725587849633066345369050075258826544813459019454216970187264469672744661641978256215999262304976079277056944606989590592024219470873602424196737758486211924530593339016295964413510566359349886460076338514975508571168271558533580530427137462069529075220040927288396678213575073302517906222129082108889646120260810087812227164941262373679141248591777045614233275057714059491965446625033276675862376285699280547797203480025812450134941397520402996900264759012262403974968668498611828456220110831684690850775393469098764291735946003508068852334727522635019504973244607324111750297127101863869380778756461116074316935623384203863269389063163634292545303029985681185288628093936013376497022122726904480055262617274890006776037064957527795473628674303704328690873190400457701293605222079518220254656202117944986963563836111860680658774404645339991104920832578001218938128792438522541988364741333479926658632234066628623772367921535858448742119425635059057360393808253544810076932213305492685581913136948277104251365774930534644584696327986548746684239000952761780334250306610924010924578635919344003667737936059203683609021138986956182370559486966834602086323012657799349961779908614868185759392485386254616427552116175303017006502925739788506325778214291840433442042669792544010849470170379595815251088064177110117536011224326512494143319953087016925912133874365470051859264147177340774079622969083385778616072839401916071958105)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [46773717399143044494347480686372710446607534793264,417989495990380429117905330012802837698463936511661138690179998372,6228816235444417873942881772020170263851156912140547138232,299836627539363550102168285,299840169602456078488576734,299838398498852220257051359,307103759549054094099129057,307091953344616543834383104,275659882034579010687378178,10304702164991035156720726702826285,30506011848044368562140501685609268,256724425065221411170439541201001780610600826229156269145239462753,1355834502892210665564414844654571477672808,51628770161163869014454755205700479081414074939374593781932940,217629671319180007539876749,124297503803767901002063565625790178190,68333364603535765109854582509232304711865723659159,8163058316053683832316579746073347212574598042,85080896432389933723555995882995458980,422942885160254414966413360092939589877975465426336729364224156606,760328331187919032806555807315598699891438991667504085,556790478520157450512298630096714059573274844377261023,28052094476910392754924553145852044138646354849621472225048197177384248290,51024549875715815503196960611938961768540438635261042761802724,14328591281155093773100549018299671853825581100891570164402793762987437948272565429245,51024549875716912878272135754915272299327626968214047841723391]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 45011801007514414467446758823035948066066684503149594908132157382337246186648735777801020909752856485385784155197031219003286128577404159917947534348502888635432161603180026137347624034159060130158911777659854863660026358780568259396044569363143825821936418918946912814769818027473566402194020812345690500960248879332972167578640362476561478892349724451023034737996315909791220617010009235217513080970784468745510510568779945684332900756516099953643864256564624481930758347130552987822166094199498097713018552149637973349847745086465945726245561840121682840039773621494909089394020228731854309379819426716634823274850321292059444803723232026474564635244283601213115404837658823140908520481509329546227272449401537951292796177893652050563859573464765090223181300695145771623444623152231749514544457890445083125148444818133869871498034383937663287651067153059053745775521606485619326019855358869832075780890098067973544516000175910151271435980735738907603504697351192345823602112053500455661342873086253368078189565792219546417814275795627941785599983135135121181231701636830040890448097753134495070406966293786312295293060413147098743668604069444922338444682348909444709177036735472305605315459719350469169750464480690705429452916379315982767569793214297524321223845680431316469258794727727330295930436151661391518280005354778858751270343808562552289284050311264926220807531128398176278321955183241775926313569152424730116251356771797817187547190251563416864492593803698602969554883254147264437906847691766336517806966013124673137700564116674835011767837408502573167647869169601440217713483817388859730684520206949590743945461120467143553434545708794242852459493284255699884813896893646641812190997212823243461699183551247227716300791424092316529206429797859327356428847835310185822046988989023237937173053829808408151923482772694353235321328670280365134097135657170037059935979203456940127688206398144149506251079596257967930377918933603691476229170020930766419782070910326594948002428925911085535975501905636547280061207614609347885997992874025432658640433280244948796693226544771615801452796935156621924393088487892476136116290991264063725979236280969972116795171218665893540570164406561905495480589557668406549506026608193692480316673797417101269650945318371395797380401515270086479317357689424448280024411054683678873755888557139182095418902069679885388567082193541061900499169918512687909991832842732258604769360068021098820642524652080219880141346868890144438715997948866011314031871327653853179036925579544348076630834635646644228097228461970255288981099339433069204443433950688851159172160910152029484742883675665006789228825743666929273419522909095109470218082869849683311044908955101527762838153225237406253403760596742009746048225398351033910908131958827134824189721833434315311240011394358299820590220740965855645277966887764008983931351594434841)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [297422908529473087269971194,422945697694150723372283003410391724574777566602882406875879318915,422945697694150723372238374695410980852169981484402752589187130788,31436548934595548849604,1252388663348007665213530046465288491115974,6228816243121226863909629223116287410403103902066188363213,996465749881514383550198154024733618611662,304685907909820437703206352,27451998048306876818898,57004228925802219595945069549813946199708593759699,217629671319180007539877332,304675872664741814146573781,5709682307680071572554312752280462412087305686,307091953200501355758265815,2436488466673281339729984234969,301050128710209930880230874,1257898209219372878658545165787,275659882106533243115152861,22716853391916786698027702912460255,1742369350957033994274338707145500012717538,6958491358395361057160304187082307336793105891,302259054529800367040472548,20122586822542685313593388487681511,72450228210301701258760147431847208425,10437935793404823669523213220000890004599350763,1350403942564537838235371818387781276345836,769327164419181450036188919917704864691484666754901485,22717170354137377332263135310161390,2109697680940103650995024864751,152368504221229941309698719303516429405370747921904,93912765600733750623280131930543355323379084043761,93912765687859328834998227735896292896514549622258,93912765622525114386178042750928368269615053022707,93912765655192221610588135243412330583064801322484,33207976850400554952181,6302295204020796213903881990704713200060804363952025642486,37340155633507915408887,37339525052583531095544,93912765600719128303980581594847431752743178348025,224886768570308230011299322,272037974948632716422620667,372358007833314454061360636,259946208121448173377922557,2505890480126024288737435624958,160191284693422927431077164956466947583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 105229084957848790366233582891772655891412160115712471310640353359450137230919034301264457814862338470677483978738108478995611823230736953792416440821837106872524707834732111077169613962223731806410030092461295687922012474279410004433121846655006524042104390280589648002857995260984035234788481845319112397911682607113278320690557673043187530188756953519860485935805881955805876520882729827389154231894050846449382419091258599967518404543387940651499597846077069394931978907775140443075621737453247641182037378462096803147423933771528511461352835151483368569144560512417109319245914883815292296611460901514837215176373329358973422778469052991494384425074571394668554897154561108627384587622776020248370516839734757792880703862683074790817319820982077741289074376486115723060136951530956357460300207483383290291502805620690642472128724254265508553966950829171158413725289045732959096445330172436853487750607037579190264496925956791345098062216756937795692138204305776244967695142798156508597611468580352298532539723427019684357390450014340428278271014593363939094085600911616462233461362059338635517422549626892483065324986783155897744870249060383903200815493349480234848590916774271225964685521969300610524582789402737216463211711046446348086850736572206545167354263868702928235346437839067761102668015964630153027255470761734639698096503414739777994450487362475191189560571154180810830370009110357050333783148982530917889032691466077929785193925172467554778242422439291964774753774848799546658928652112248997890367312496335790844698418195990550928506032499821864064153496306285725506919153244397954705444779988309118444616586960269764926508426628659611652816370893152829857249839406978612539813903904146960164305855806496963260676609866064431859720181885328414007340299109467408978723178948104050660105925115442878527632329079305249995149387432553708091034808395503734690580654322880839085293720538702005016059592972713221573050692379071634077638827192190878339903453505433852427927842678531645523841078546219701546361107547686137393602229846669399150665165489111032193212426616938887282415178709575294365573192563954685978985526004269831416401593626489169861774245488458121470084993351850668760835676863429886349936042331143567760511715152861374986876181428830104357712586866880746934475994482956010060133976301780550588121269204400074324612059369867174726741178451761727805191405075221251024790448789586238993338904774368520045006604588785278742969195805086925004642593057737732352700577125953806070373233509641375622021465280341358019765242909585355170970731010847266318621233111336411948481968059801408711073328200452279449181477786030784340337202132917337906536174012922533523262748302126501176528655626687723644468287270151447901842383576240941600849663786532922750130400502183467564150698927507844138702431560681548392232950574397690073721373561303871872520474751785807562716427262568752992215345238498557750725525132541062743137449201882836529979640985161054029571714612388361073233909)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [162184477422205975480544065952685106688,169496042942964940166221211497315313153,2198842669479695075289219245570,3723877190198438989235613902339,1881891329073755308344841184772,10304702149267915897954249730958853,10385831768339709429784969992775174,9573941134288273868821874663761415,10304702155317857712344025053406728,849412585440368863325766440485143089292809,85080409446521439331226377345578444298,6958529483312086994286053343655523115944060428,71786750255154611560057517348058441229,84415389889574636852173257515528234510,83086648671663730686843616574586758671,83086648671663730686843616574586234384,466979008735581115655954979302716304633681298799666706,1257893376615147437720800994848,11463808170203648611877070873128200117089609249,1257893375286981864413713475107,155537363788557405020519543033614444069,165507141456421115679203858479498274342,57004273538210231855315483281895929921786895083048,295005499630151183516182062,3763488853160777663870545045039,138253992101398207398475047337735366214,308311063262366074879845960,3464761277058913741612012317307490761181678425610611613231126061917813,2545513032424336043826134099574,14273859984150546404214073169727149656487241349,1383072378043170102257801987167941849392777,3783299521305032704646066972299,37192960029470453769871,256315298033210503748822672,57003604401506774526936707316375065249389517940369,137392484038066351013361660664827753250311384213141,307093723817714255209834151,203122561267631672108394152,3464771150086257668848265247122586105284708322025805414710306153572040,28383405301005361039034842159632774804351481553846779502081050124286306034,229802426671040102448219702521111211290491581496179719629606207932307187050232,2466273990020326973540907394809,298637885547795384210630423,422945697032013875591517016141116573289601194700565683924322101081,4468072241212073819,422943085757691954732319260452716518900372096120700786885964736408,20122497724708303921865132914648989,49820891268659276075267660979906452322787549509331167212349363,28383324381666621371267645971263469405124942970685821955894967280534955999,308311063262372671949613024,526612685010589209029905382282751995758402083808774561865683183588,1552349241521116517003753296443392321937792508573300046429599295650832989575555499639652100081,1552349241521116517003090688299876968695174071886006096045390976814178110118284310798882711549,11062443785208778592111565729446475654144468991]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8377624982095336264203306658677267310536567622019746144846349551992331443863780224533996112511261461853355866093263255178597331074301075793301175773615784912777074082202980384296118062162559796137269282031206478882669080808791721507990123785143909710643683304999000272649744742226122464719964047403356230219472870731994022914914105358642939626522253121493913251386737044601405100247085095031335974563895946459173146999631680061748557970744041824877526659163535298360822196847755828580648131846081097737673708450518346793533595235648608056123437331967793040596165620559984754596685816319390454206270907222003556113873176282073613482076543058030321867836129983528371885554480943411318161501937301733987091759394994954676176150473571241170730737622040715181590983624449320245214360895482404687153079076317896213426987646706641483835233835179477458604116404068098571551672524895491971770936049580739673991808640534901758364378749946914009537155809944051567911622722682980801670975377961551989202288494718001152906885490790055994703464306162706208426666111942901329094814269460477466657420673024221037211265230705283109740045743570960692804970269236210582489082850644633333699273427974901569205283438686822855455482960549417489318388623261911037726418527094758994246798880754945747613873137643752636942829803321257179616089944732331024400649613901733718246390776565514091338888738002521550020950889753815581457313726262519746739004635887432817802083663645661984650736848437275663048619387642360292054729544586406436099525271437891166438480423279882807429412685173571927437105006819876738837794768418223396829338237802540557318030597976619902588647387052579730492814078918778611675573966689205545371362506653846777628845952578206215688387182861241509313800110546832769794825596250718901336550720275438427795650791352645836093808557566115424872669772514627592301446653405968610292499819839953196397447861900427920897272761208350052675486920790283598217168170666715658503075218477159979187518746906544102656366753384260126125566542206653851805818164981043906593670314848284654600777704916341233819766866436406556743887241797881801439308222443450815603472281871309088018570080318448096792038080781655875497759651117449017320863647685105763573701960045798138361710723589074170795168504265368705068650332971605247637155353687190547890171358467804495990060876406556828601638574978836722902112065019428564844395005098944147566600026915019072915378142069723610307195405316628708792553952752416708277138109080666884610512260478302045719302027074681053027798273182363015534366305169009037802647042420556835328547282047083710880063270636313312127077709486781094259533914845071785635997544414671468977891596774543074948325287842650694328568141557396279007683660272257185654943991262775361910482601621295195339757967244071661243230970752264579055756512609909737724269173126268100481297637582228216302574597225107859010294195872217034414929629731461760109992574992157090122369721299111181386782807324847793286)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2476177510334555939558418131091,37488251812315718527217,20447046011898444968406301624445210,6302295194155258672273493205420869093364943882592183003594,11062411092178525268574409789712319728727108048,155537363788557409153094618703893244385,422945697596071012045646251998511040535481736792088205161350965735,422945697424431511468666699862376173494647108226789423476787522024,28383405286195820023143985222387130377612882552808206146034661499486480895]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 642356785632393107546497807582484286459158634839065052283311706813046984462345046219658404094079510443060857518725521123562048426745547498604086278759954013373521665107167919634578912955719666882772715997844601042605753293252392369091889546441088737296218306329366425566640757853656840364085749234857426379489756063714357000873575725554155177796987821001980990208837015731130049758867818614793555082582032700251914310717019245351719131578929182788214527456010567319964973621157320662581660032604432881533899082840884159747627049433214119129070119975090687929573162775602806212551422622496021828495148635327394836073127530680181893392365810878658380416502842840368753405089212846441666574480869565094150826517943775503305561758738081585696933599858994425613903713147458048588236755253854705649706171450612226448139941439563052813260529293635093811835308731770277052956640310991473116454162038433181229809960755470949365119226598870570721730345644224203663141528498292054308433762693666893886075265076529709323736596298911549217795149818757644212717326105887351034131049337971791819131750353937110353156239384225278473502802614648708937853041691421481124535405341683946162103765499946440189282115632199025453805090995004868875069988839676456226942727671942082060545945646421372484057111660536046464752381390537861251252965548109373447192623416272909314569476493744349344824014747703946877600050003454059652996912629244138925860813044138787264310942246644621295487505010137734922925249095928760200172013860236628268055538713901249904125695168725148494481123085343859222501651692734089806665217485546773164453002612611755147503958966026237483303198016945534605133715832570825240160127143041123503454309365844104741316649302595705213551832670116313507499099116871960443163413517131875086109278997864759610468090185949128245297511231107344759089706811921041424554532059096570010439290936434395444988658118366393377763275807743201457450091489449642025641234026700712740420174255542258230490980512846921631555059091396824175380416614488243279036745596093255876630103438801697768950772128008158457821075355975941925409090848008165214823166054291989570142257007433886997176815846700046839771200021707008136045006158037683303859867204419185032598159358459016551053267195144789357146771302919142784253803853431265133615627639812802316059804028902686536164652810773442319237088844914643453865493923775882091078483116404192215920012937889200672078429202833718673265830898730903469467262045163029817957768020477537932536261743825443245505252654655948585977832124004903774175994626234541429233738339617287622408509911586298962233249581052471159545067548200453819141434326313117471675296985767863984837434690694048320176058964675959194450817452884633798835378306006969045032937687038969051598666515194487972668934940352618368)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5709671415985387303434368606771769558005459468,2377097571032865093190471789142,1241453764697086531878890764729037181823579,6958447802918307437370203529830940570388998758,696982703330828668123036808334367241251443,3109852884902137712962876287743,57003961207984767883018074552845929899245953035093,696982703249649508479343382827343434722160,93911516579318920854829150519085743712949460937599,3723878398533872721526152506241,3367377053923592939476976020397,3783299521305122776650426035122,93911516579318920449091823130099784340247447219126,3819448341754457016,265995560126475720693296057,3723878398533872699523302992826,11374741344233143026665970424520516869722549181,301049243176385011509767103,25475944480814817207829395441789889,297423793991242609478183874,114733454310287781233566183637665365503833002552263,2545513031538676159904008874963,51629137927156910152057899038554521950646888275409676364819429,31338430788106638335012933979928936079716032239482872833911802,191033303774046917936163835,408122495816678541507518110504830857395584507594283346457759984639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8047590556043530328959636708731975475625916051515707195238854211311267600031560112210830227615828152138822694274501246428689598931270769346878617772687484606718237862254534012785234101478638559302083519117459868089210208401501824425189954223498102315078486065080397482459914134351135751112717922114351068587248322590431065464300749342509149591012786520290215869296872859570324895366765562787457404442326624104127077021120810779956923621333318045391462024775886013795193623730595108984882175262343773474803943782169668498414160749584377483295122083568880420861755597619169754174222871198545520637653982983720622392223672032910597741566401632753034274319084902821344358731955897677743636472794888398876422652891984477466120788000176149987338081598692306664966400131064355618633963358891992475911175994964781044934437482812860589515552488264575369741587241996021922795525842762903198018634840514567054061935976268348097951815528015425753596198254152302439805242095040140300396334149527698750964356506366381785674754749407925136381116573783122553422873651830607094404122837671350987995426622175284463060985994968250360387140372380727987965897586095508057699299714559383792020692109841828209626812730558573791851860021839047429440892951549656736792527467357576220362214815658396583017632787867227927749219398823040752108589355826639186517003277544649509101806658915880497524476264294204389643393362419912258782791571405404300428523506768597520110387759940120658911126158575565742307302593025044621929375948410034500937923908623579725763546505447164973430671009410897505691809953211380654114531423076471883917662100052701978161318410709302249162725607917943745514252030313883598439954776623870768479419571228668310876788963210233720949559902358809394436421154448155803136404639205003326178543737082204719599297196767116889398994023370407162758374038649425396003813230471983889529527336122916327115772943046510591224051842099458397711561605234168191229240428513580264327287009499884363614063528607084648469571196031143256253976365026182076556065451586811592943478627631746461063374025695056120704642757978142834024743216114700287938479990718079469148648030801955675679167448492330453579004261287692145699294649729385600976866279630537705004344954493632503151393026219143301636035710985000212519206524671579886848815932773940154763757960970240850477182113606137163404956071815148507778761170434541578416848581627874731201322294255545028408380531437403421769305486328990227858288992603811934425831758673344864600142519422971720257842397017009565003122946749852964700116272758521388169587811293599405818969658761038377041954026809059928880109956975290666345138404733032141694851302564496702319038431659254678962002561350157916212122074713415005420603007574943537568345971500219886194119772481613280857720075293491552439835192563016860807226224747554812017635154182428265817016327488134390305665461752017402132391416065966025432595697842839477908892870171240891767898464630473072247914757230568671933)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [379619974628471217819823193,769334106551958771825699493863499652847221401398946907,1017791214227927064858658581561290757905919002899262560,85080409535653122159773757138315390055,32026880723170248698984,31140950614475461438569,34535710009978527067242,10385792165138046678268707366710380,279289906697023172663290991,3109856503562993133414639053937,23204007592447390921342438517288065,10304702155317857622291826936687746,370281917629002884968490368550660267308409695957223112715124845701,139587411930068609250613388788700570530978890493077,24015403004543193405104728184106134,33832327020622881016240913838124185,28383014273163936255098826135553277316707894286618831732473623865607728289,1388518230497209830032462206716756895018146,304682955638128525574450348,379621450331966111025310896,11463960647280897752212952958483956663134858420,276871021986040802896424119,37634745028553745444024,11463808176186391656383279190686008827106438330,11463960651933195737460158513647281374116064443,11463960644619034167262389562212091916243053756,20689919883639926498482009647492285,276870726549887625942936766,228514579497248373164879039,19067346923597937600118811339402433,19148456740461411283093137723894978,19148337890964084968898972359732419,286543313914598158865673412,218839925989115193715469509,284125167019377330106543302,305886127100489819698900167,305886127208576210755792074,228513103577578491305929931,228513103469492100249038028,286543313806511767808781517,228512217863613990256389326,228512218025776562190560463,226094956790444053603691728,226094366350518506822184145,20203548097485172121123833586265301,489637979093079932081941721,494473682371538448780766426,4050728415875548197670886124765,2357321966164777659880600120542,14686128543952392512581696410758367,2268127411224184533964024589537,116985045916353089963943431456661843170,20527680413850603741339889093717219,19878623499493859681524119596051684,2505813108578240876911889624293,2505816735651063798760880352486,103688383868510519934132201665868213479,11463960644619034167262389562049962329657715944,1295943477572828307360517755376038239415529,20203132144795973500742996767681771,479966572986573441640574188,103687897070871782296988513330775862512,12657233855728945638843095019826418,12657273474646496525424750948920563,103688384304304099831715761307719183604,479966573761269555174190325,493264757849096867300650230,478757648013721317204176119,484802277111794463077707000,489637980390252979776531705,475130870554877429680057595,1173454295151523350100478523366777042496066814380748031,4040824899104121039880813686016,12657273474646496345280767196278017,493264758227463006600441095,12657273489155673152846862868163848,6958529483311032279276102957062569783102156042,103690169502959135913227271579154296076,849427873753127695421564351178682978413837,73926408401774101725068246351558930415994308334861121489874190,103688059746094045972994596294829059343,849429203954243348943664475091423562968337,849425214648019788902557897580376987610389,103688952370260766705426626351935139094,939907785061294118530882135448739313429051478240996631,8337242716933818750070821480132316896531652556224672705817,15878980009228205881212019867121577885512051994,169495880168690545728912325586772176156,51629064367370948589392693184625271731299688046176922046967072,12657273481902561029092044146879777,245252951054120384636087392799660191011,26043812382788046351577120617671977,103688384165634261921698070579078376747,310730685608737273411415340,2317687322395056865618732920109,36749175161640532421935,85080734083975371739830841334800854320,2456351122465134907082534694196,31879811257309774589237,37634672962161467305270,276876482852898336198143288,301058836402119036642307385,280504588657459513487666490,3644649025913053013596536548667,3109856504005696967994166816060,3070233959382329738054484143421,4120018002179320646104241581374,169496042437884194769226513167057562943,10304662541237634246401288803167552,84415876746694950045612314105944190273,1388504933511168397758999647921365987503430,11463960657914721718492279941714413145377615175,25962752021863399948954746429091144,301058836456188620181384521,2773053392567967126222205529418,30505942512520507894598563736071499,466978643360362341055538864930029796101881196975009127,76333382594341601663860654159913461680732893934384926955810153,212686864563107391414068152513990536554,57004273538212893556938248112494554202790798699884,3783299521305122719464814521715,146232605647931146004486498132981329269,59460533084716468499094977858665441810353019211620754162593144,33945864616753132088700,276870726549887653323353470,36750364191107796839808,36454369571815103016322,2931576218994883743416842464646,301056327482821820817911175,34536232493501968690568,218839925862992413916540299,939907784882942610096387956626444517664911505351650705,333675923362465486624959892,11463960644621873853174218965904472019538161046,3644650234838872595242509938072,63076143708250651719332845996402503101909057922306007238585759,6958529483311032249561914793942660736839724448,93181881059278168889339881023118137340120882097572,849427873185150905510389067467705453260197,406213244093423620266143151,301056917940763950630972851,6302385000873646258792142001716071271593530581629505777076,301056475002605855333821877,19797483953931865767741502608256438,1274166737589523797653301920972597273439672,304675872178458608581356985,37488324131594597608890,32470161148235592412604,297423793991242603572080061,142243623358560248810873868193979313598,19148892559436278196838612664724929,278086146560290297763212738,2525680601992122576208523046339,257525109368818199826410949,1143442349216447476314539287007006535448767232757083590,3050424504739119251528302046664,27009258244327043116490,153830005858558188855064876235695138829501859540440,9220415122702263013689974118620887588756059252182838029785,1125538955407991090538326908843219766863535764618751450,2317695794469416295802854059483,2466202654098441444616005627359,19797483952722939948142266596339170,152877447324839575794104309282253975011,301056770294751575146147304,256315298033360053704994282,20203548145847665718470576551374316,25962742190879372964783418978610669,13203641914912256552917618882580156597536042478,849429202413077345224057924268376690142704,217629670598522693636238833,57004273527315878147117588649026236055796210085362,3763492480381408793662777601524,257527913382010391804915189,156867727846895942080065479104049065466,3070196483124643542324197961211,849419897817176200851592864895595791134204,18499786111760451003080585176002047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 474539555599159936242014002968034513040797381329578758233838197486182086051886955764857197828767521262566132313780840094118857025355081995216088378976907602624686806407444286675239670994093425707686199867733162240820722352221800336110835412129045012319144728291338118200992951182107431534623901540750505713718546592292588207140152910804412521484624709077401211313262710348426084401050149450816499794074475003678699458765630491234237339137339364507426625116832157595427532554343552721928601200274918251780475489036059935549734450476716495769801255919165114036370480130320365190055036290397308334307854837237276438152487162829668128991387774921234860497722949489029002109606118906875191336526230534366190166100701154124045932155288098655904053065496067289955234129174587659470268349159705393663677532210660836336178897499825742289895083507570591636596844672028209697204945647922057629712140020629888717136177573347305511069562341238159126894884155241745096094241032959304423117850808534484194840304256742402580525668992199895016535808916167825201226771382529088453266184630732903732523190667763728603858657007612023517913803141739246034562133678278952258144315603872820912414594166023349308859725813811149231256495213149842563831301655098289548578305948744767793879929385480574395321480367015245147527466198376351248891400239048461833693642603023818423890268097863148671737875881829373400566382984910740263162766833173887339002267359934942349323416249771760962973987468303502156838013615339695427238842181931496956317852741444633612035619338989890951431067170613595790010290469507514769163279035497763677614340175516973111495241357161221968189453155349229817596975074207998403402733398334191121768473529164619017830150140224150984057192998692909045928299860361718219799241581626990985208542801735015532806059179942670616942181479054074707406973246527665174476752049198337651117682814823760442206715549879068388370114448190453728440036934845528023803315283985266054477735226900786312497390452455621945079205399234184518758505128753932852730470834245086275309856769385012694666264696487628719701172541339237230754308524534580280913998412170729362588867253397100863262437475762121558901680740894826971840336738419451092872314112043712765866072079376068099931878735631388314100137309334931904836557536118942711941843359960042194222349148680969304813302654395224401833541429567408291670914130806413885193858711467412013394366976027414135457281987941232541937598951761289979178769043874589512842055565451137686691570015365885150452927213508926223707011362058654075927097226455531273074139200008313681606443583059683974378378714417135046252861698293698372079779229567457313111759306188187265219976739008070470843831471376778787116248559363985209247977609396847837205625633106268429470213131931218265408474479271905945664864834911804215899272716523537881458047379128206485997567952079971038486643443364157397984923015383454349884196983451014937502139611823404044746636284124290340516077758380307958900514453079345953087793934391012268455280608117609333036559504134891785062492164968854699966593264063016447636492783735224364000826513626273253893916652763664912003000408360844266395644670332511039293135447248245480258762710335447314527108930404198093862875770042738920601664402690263594454817309022428474280337891893284575055182961829026957128817877346586652132175618418362969217766826319405315714679736152738474888671889208892790990774621601688800565701449582437339373133294038460851413916788877944948133632611666978079523525926606363348442388720922946395638684922215384564818041354303578265802293876949935244170020556878116497247588979873590907581786643809005395661321366917944160285916114868784376)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [249915310332793356762895686434809458179,85080896432389933723465926091082083848,264782796915679820830584330,153841647000002974924865668144292471761146500492813,132938216032259356837265275783794798098,165507466361258009233949853438532529686,1355837163701031084945828950459173735116313,1101538174270819592625854909522506370946814844176838170,2317695794469326098465712647707,1792733045892301342635363020317,2525699944805182400079638375966,2367224277700580852878193602081,281713662087026933195386402,310731423965091309408529955,288958509042536836466880036,169495961308245780162544817367583436325,37192905966481296633382,169491823686779487981976095896078528039,1742361375101885261485782379882252998782505,2070082395627236427006391234090,93181880977587138040155740387397711897877657038379,886030987766058300730761457712697221539180645504855596,308308849310788272138169901,305894244352561382026784302,5709649626613194293898301844227126892295925298,297422760919493896913399348,422945295297502811940520373547421861765976667316475778209443360442,6302295194155258645042925725016738699236975119048423386861,36750094003724708786047,6302295194155258645042925724937500865316153864421481787322,93911516579318920449062060578263106035891915599804,11463808176186391656379646066682466271794966461,1499405703259668047338297752031686946191900921650628757524026324041396277059070436280204013510,9735465323268744788859356082525084869592621416900163579851,3624840776063483376188650926028,145066526771815877383332848498838626150666077876176,7284828088234227213618547576209488042445511179268589414867003529924735635791230197053217632506161441616244702,279810931466726422837532047846871838690,2773092081736095763897082097636,12133042793893494673844923472886201235487731685,19127145681902577422929115571277810494646544943399713242044890439660031344748812576794525600497272884770091211358308254891820025312260077,19127145681902577907096043365767653818486795974170318913703399412237033451391531330503207931974150168740407852402448201581317290743083007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 29244491427607199926295261091488617480191014873572476944985017580661216924316848888946188125224121971976806782011180470518030482941188018233518090316408076941690351941704858250140532309422066418816216455621649583142282493076763247764377821979013761641980742072851320228174631751702681483468187268687369182558280442555972630376497258759188551718986379740995262031607405971702779186382371140652370253671878994166621184030016469128398014335487857816787996270194914070449596556789357658592110901303600495399789568346291514371823527939738258872897018958853192294753289057710135805734481395411875063528091497187528619535200135260894652316486718625036716361736390068810734370174429337903550303951402656244326866755767345369504839892128055559915439308279398895121095130702359413706895856997077276745096597702694216778819876326254460718613568227210220596586471631306534094501173733147992631670424222332948812043858985778963858035491143567270701802931356600528702371925845087847264287549003406791169209466968862208488428784524455831236427901834354738236898676141071395200133461693048303891860477178727038099922251819875300998260634799043992350390306909771776768161736117370152477550190990754443951213245846119551590282853917604248857208483306895876955463939840791420215504481376208349809639866058894639363203445540964510018977013450868144407512852764061897207108955720867487799690840508553439819088330296525298750177236313831428124395043508006547610715074706094324948393114691258071612641781938859211379180070061184284882298422465694278847036403066615521014089943780457178025082187789257348066909272481736013032836364398508148733364451969255826994823523846910941175326585699525511026615219252346766958543670278198031132789770782814391645593168438530363251300678414982753591248409248554058783679707375888289911643269661735455960596744375662959016780272151245404820441997841659003399504209297263133252326466288994951322714961388503001302706109002537702606352787053005371150350723184162561046513382802817214917207094693559042879944650685435117478544409779302968753024100138614819616607839939711903190067024788667027629301603971645932915009429630775396802223580033027394329088947700711072294086139345060388421988376163708664075277896813077657209146325476269510916160491916080524947932768530738664032897363189398430730203790968172012720628160828634855215530497644070551976141137896879612012963008514664981195246408125778966511362141842929889070502830208257567285376776930339546111964766775522013534710980979762014712418576419309811390677013080293701987190865695060311620633643545339647687072155805172250603223596194607810324737974208031887292412112112615624970904195939680883202389664626389228376747760218700085494376087727529967962958858505510766079756356243423200751047757076644802681619964323025504013500497591815312991735370395989970126623880252462554163185732773173531766199414054468533099839047592304161326986667983677053548736189564781931383100098715509438564118)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [34791903837925602542356851046419629934562400929820019883053471092860526553732002170922491088176286637462874215197581920252033,479959195063670864927371400,28383014287976490574157592766681728078369882487932848870550331612038213996,57454901129252950582087701151413736621777381281056504886669682,100623079672960755148106437657194959613830671380867056608009637625702632036419545114236680841854103947,5931890845475355982299485325961132629868259193290378650762484154516846263552016231890253285731124610096318803690684828693596229868509955414945835357613114700222,15603727120481248388205967831421984105787999230390144401284316425189875145346074325488,724106950151070704847997185208786964712731691764938819122640332931348994091221573373801470990436304903657478331660334739627824672684715950033813510300021247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 223701740255393688189399845884512802629289070814584079207121175267828419396682743127245502320138812584721522885328267177747316222402157188600352735399729632516630360965793174332076055174645384449502944077856584360171848132464353774817923831540409325743126105376999418466736002693218970052323138017185131330159587356069341428207573589943898643883915429503375617343025936966522293380256338828854907155688533076175452302739145821192681731477636077382632862508689020887033087372582472905335394289873533865369219683485984301301183084988218893148730161381489498069728766848366547029889391931457444399077275291547818027688038749240455009348559996614524529515101420827553198021077425732951062352584680618900808353357680165918092817009110450708584686054602028236234670693623467985982571690798206162404317625326714639161647365777306735501891130818274841081956922063661018193277400039400282681739653661004483766708142300103751714256980069331740708564309068253480169609871702663036319572026924814143577136635487385665388337838659120841316439201999239214786301217216668534164579934588973957357570160114245450585108782262417645174184565012742224577958788492672228933279976453345430116988010428762471676177657346014276004392592596620580863713457737927047917171906583346221443569133751586018157504364515432539826349156575676141587323129150957255077380219315220036242079932240722142619740104728254412239805281979150391762867540544742198693312778220293648067241048570623820174289816769234824936549273177569170676612852560931122557692455667663210552563513138717659663701893803994928458011269705455179746008927516628891771430987059634796649766706226374792335928476573725475552934731152892502873747760752949158058251099652282589257839949452941869333080525465277361232308786366482644864111548898455183224066438404556151309594104130708537050937254719572466347619819953634196429452166600841978004168759552887052078054531263089087560849632300453663252909018235903093709132353974989522433674991434232461600833310673779641360308288606820615465765946765461931646683959297435664680378644956628630466227204607217412322454542383109577605417081896270804230814019104998034744637049330718836725783316707214844045953278381503638212969944756678808673302658008283004975177326550360997979282831063646964163227620680013390898661684759791468932176521858049400856500139204919021978591726527166527365396660715026734877915613295148611922223941771994329710813449198072252349644889149424570633605403044369585930256440507956192955950715186607763154135517870705905065775081750989603217617389980719723856624939886716863780051847475520663399651431708262032336600791088446905016634769386489811119781325724133123257071230440173477865625692846710775939507563234018957150577993945870516254908301843530666166554181129843843053672296223388637)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51629137927156910151987107675079917248639293247114438291272406,40642200951209608434802256089197816505822465132143411289129583178012111579,1047148401221487712634333499187272255192091335317548360575280416886651970188729979762371146478,2931567749578026538715784065776,377274085276341774022055551090322954317098783272037102781044073552802591453949,8578361941377220699385798298540041624149380501900292202716339949542081246477310326659343683072838,40642065937560679984647212928266521937298940703913101209024173527527994187,165503733991784945090620656978087392092,1904751845761871141138423782990778746290304280676898278348952915111201614699836322,26043881732821378235887833511900072,134473761853064077897493145432035262314183623226282,232513653047103410783498996947116546188913999599757209610706944447252393767918,939907784927473313786086191553278761829983795783283697,127825732570982386796183286827092678737997529945350221331995254672653787741641016468583423]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17497404024695087144151492742448295948169107567103348543791502582861361415964570640924710763409272474445647046687039248354576785702198541979857185171254417930902001515163703861549706721115232308093282392756586915492092376914295618653134797817682176436806626801051653997021990108217122094147149872059212448290451177070189966409340148335643826751653460053385504722606915336183363585360412188916888129251834745553631515374455128455522465508515324800352659966733312782063882036070692414757488895481912619744053480476940213127492703406072132149575955875930614193922368714539773067731584850374261724724811737171169432639262170647053292624992020616254442654822548831472846481911154475455063566578221546971723084449852720746892521882703731943403057854107539494002431369515195161633336554598061867041797836205617848577636169733894928467314216180543523460411351163284707381784947424130757501707398998710954290237055149815525685829339430245881152687269880171796719899403951475883272623954911485058192955155753274909482180187958261450751030330038391476552523085028437815474473953452243663574245915032557396738509762600138013063301650183066450950433631714581760922208616627049855862620995306553341451885291579718511031807986236679028009141872114228283238234972872278949934389742329649507262822550411722613955406636791828519537296833048681095571077051942351593804732947833389838822225589604826079463748340783983470302194492040002587220635274671721241895754745278526997036276098580913811042849530114614110778193236187793079154855036421917053870136849749660583577502802366368744610342440295994478526777718276236061389288497366694969873997651763266467730040159724490196852206417629494701657571781185199578141605190207770138445080618866434501748827793881003806299900895835856067196351871683078950814721603602714457842347266480718081269687651976850104713279061202270900647756310595436677520781235670475681356445807890776309226980631903706250867407750646039106304279227296862610394594060296163391961466757676043281409509374366631613746241098117011416019307215849005986681045372105937495394618305074022608937267448746066379908720947124542835515208285678050306325376642454251580330689419839169709403695465793408751855956660590881373217760457480360577646221508316821065599967417355619996150789760116280007291001017296399541984301458725631969644339847396785060517975854043605893876389615250819167656757538870322732522893836390543577751141264801314932589982820224325632021784624588812784333506311977206193234196122109831934038830029491369416108390355712177856481604689749424232897856280523904939935511662915009588834091724172743465800690359623796460641338458963628183951342470048799322326721252926387866126657243314579114449724470943105343514231420)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [310730685608737272874546470,769331914299502775471322118997100825884163204023465440,2118576897645863594323922887311284346729619141889028239646117813353427057871211045045768791109136218643289672619315782960126462866943]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 12589511958153899514609985572279290713773100026597650873369956586385618883670769160984476861217950186408035663685277985314481898004662903634913585027093511732005743317110740580472615108308527729869130859168138344467430995659225491847486905314226320798170448129704339457019444827410965672033388005249023807381183397124792256814142774599036366213673660420700410428948135241338315328385571626201283180597760642397817069567752769146845521436863393718704650817411667477517417588001310964904891477290791455102650812207043871970178113435385637745483059520421339967650365924347335114544344335083620419203250472884131766346549067535273894196944543839731618870998790417883483164505127135664008976739981175413340406485865454599987606244757094018443498399634235185220659612114058642942640278552952178497120554890821020448314629173544522312760254301969717349526386029416538024812876387925775161990572348536279527105416273247565488008778779624583102615243470543645092026793126957506974276537167045961001497962787056889304640614400990991109926492757897661933221610942976234691435967693840713791992583353552713392916939145198455375493122753912107576135951722717994106186766956848947907590311893351003156220278646851348443176081505344324600648756236168118495697685210103074696988247117157904017302677070074155021660053188145235545785832108255931877616317995120413813858533973170355622088326359069355212350792136870016701778775723244813594100251064513041777593488138295411780508143611595431159360979044818406451503409684172070951655760808498863263280434701396673926833633054092082767898508936991400041930580413380083497154444697689293043616904662466031282211471329252562505446699054841061980224245711899272736034483426214622037867725039976726289516656522652159545269734777902058657923220384520548885220514487381153901305340413988564207019775374800432511558352328787321463637053424718773878592295702745803016278435390359819295819366729886816393600162255283887871636454402527819781231633315670479454779373169552930686274921339192335555837313147921385311474770888232529923856372270823946427905762950439572863732904704862530801184485314960370118041270915249463560150713878250243365330631963425550925495718274563005600415283066249705481174471667241477733200073177111214201863578868382410501676542251272997969050541567694380065053435276453000186509780862485581086420863261192862131261846428543318909944087780628424295662445058100502301198301137544013417717397521915346403780844253160600731778582222622601922282572805694282190979180468963785692144831827228879469275184072303824632545423941239028738671055177980797080884137179121581787969710235124792748498562809056539663783727042355990244431785018714236807426568426034672141865530808808353019944092329333023096560)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912587194763522396401625854137563728188757915178,218839483141150066235815467,14317927847324904284664642995335456950452106805,163511271291118902776938442394581218870,3723869935610359491758892267063,20689909975282728002858306245637688,232516966667292003647527696439261363541074046836851681382574821519292843832893,1241461742336720842058989451107085862188606,93181702598866749639148123367564626951531888784959,1904778988177380046792156681377252084542884430734896194788159246672505786950629021,17850659869129711178021373298783918,769334106552062223647256297247164101149524757771597550,6302385000874538337608720729573257120830759515383145576393,4266970492874254706991089085028143073740556135927817058253,51629137927164218061701531246247645477685561371494549027698652,1372183346196041609557890258582661491800032,316485695030596326814398452854395567469457013914278076245296461093691563312576545627793992554759547016163977868490751]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10751698236280632814120512593654579726785231094786951710501641717793050187858899916388777458118008193683355848169058955855358541798154817191001694111072308244090492346809084616771301994620215089369705724578749967054066943186236760481036133410138553818658145338838025956648575141330899648643374745030985068990513252499737756521654418284634942764319068005135410715089261007082997421935043952344445102770698874880775593249913632050456694260910971098761557606817455592880456227428775219795914340812839965432390065336807694426575007476581609651114002535567816186413644154050997814593643238497120479293358185439521119005489425797794499997506773208966107468997081286749384664369252988557053153391777124343683972781177099972784185854134780846834536131121067288792649393401744636922112042661034909508234202765421625725481619468957255075952760294153024210727740867061921043210095444598400554811079056280609995322478533872769927524786160129068101264463489215299784350012260216185088434731510500103668862122709371152915813895964154813354301570533287784888810876556610663001136895752259182145456637307643063282005594897293016213874325210150883180896423510523116629748811908002567820706649725651560368924415076240318364032684540925145585674327687706598596328035164638328689844081197780431499310581483371616069036333087866004403442797165456082777379425319922913408197404563118742884974730012975868096069535016929827046945193232345987955127141930118839502959397917409828862009264513151964334005834037331135955654122636585839794140513078514796708748587018618364399636870025479057456137089762301343702058731913172463558988565009000943452806214350722567964150673268532071360503508047550082506347392080669214463586260744417234055988639368497970085487522516739739879836872768022188237956665681769820884421821457775425804855554616363188294378988102350915834134763925270393680153584759113809932544518644217910881943648775681441871713179775020424155600233085669024364201908453928068490384083039582135793571701976704350482362696039808224756343615573130463940449636899826763100070032764129470109829108476428650315928229738976015763753819068696079940690554100517747319361437586092273160816626973778879593681858275067189815479355977459953360131878200128720491361155871653764320582224018571715244931978675913857123537619049903407092298905600807011253253167649175889966357944418519894199401377388022812480877073638008407693194711277426608407639108079634247228677256397890060268539752697959045568352703195510465340406536315042758756318737903931491355511765264796013772152892744569231154670244274741456897852800724486946153850838123602906553515039931808522620559088967579037683439196933836968711056270361741878575713497200842866568164363483908642742994872428800371429738022692339197471874841422303258934966248707995055425230042467107613029478852)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93912854803705905088417684981812128376081236244945,3723878399419406489255348451794,93911516579321580122117100865693690863382256564693,93911516579318920449062060578263106002903077108184,51629088887299602443543640207650529885087138330687151664937441,422945898463326544419430629398255233335292920649432708599971199487]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1509815201797980464656593800495179348482077481230307409912757515779260749727848535968454546516106085668263878795091422520825860951131540393327280366173895373128431455738833589861717821966543925030162358867757457805243219743653901728325535202607759140666478515138540494204986154027871973683455555300106165733910513198890880766465335471566583373580492439726604162869339366673325991385190105066960038874265333155756541867346474899700527212456055949015973913488129420085712950907225016287194543601573793596307160970221014629543902351598005839363346177037656655900067426191641892352170779096023752139540223539944339492951231105941533566999416720214524183309087870484482787236483565178384663251597997899221190076829262790118463953553651868808609405986691490362884222588213331224471283806094531040305551477283290386304148557117985865443676401211204780337330324459975466330338695439068389295698282869841037049567963966212453797982318952540098719229927696836769106787998515603217974517380395465047846546232831611237758787378970501670730176946374679720493577365461765404334319411075596853717700096922422636488746353202163576424218209345255906529798156300215574530053985364383439488815736912842395239166079491757890737534321612555913042240152339468923854677793376416347271844251226395229163620438162919488758700572473007248015080935479915993986211131782612596489286227031850430165857394039248086820429938490639864148988484562141551802352390895142752228264418283552519335116867465884059377863197617278108853605331331290810746796767025917729487737579287780451472953284703189207627457203994593209312108908646033402351680766957121852755404723037512193809383546799273607910625963786992712975727011734598590109445796639728368631043174531751429897493868721767570028802846090359288763594112582103938116165152044739894694364836674202083470609837843845640885613287600061249241764235749278419524618936182111085603533074497928420904733793830850001765936137255660737959635334390006550223318148368981742721582972887668597726632354992515994470071358324366375492366446570680449644637361991115272773422154905252725439996476163029751488295554018914784100003067383029798107813377145267826560797308588608262078551045725308613401084873471711518512463710066529987283463228236490069167382933170581340850831640180293237840525698964975971349864028450531426000289323443274802139165963446980025101818270301253719904431806096050337504222487317938701137806540216000190802703576241745099883739582405552234456323732291343620003024551646720850511296729651159518087901377553866221251051922495120989406862185669246012199413073346992061289943220227909370425468945959118890517932818887124140607456735799928184139797738219440440072174422714468495285567198943128635668266383078491431464599589569696904052619960832236302057178738013907153259518500365)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463808170203648611890376141396273272628067090,11463808176186391656379646066682486066762365756,310731128745005373267164040,6302376021407586497728600242263827115637168950949331221432,11463808176186391656379646066682499260901899195,769333375801140106373185518497981577047842822288194553,232516635356477790142668993684175277761056185126073214449848288678236285352959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 76416597065396604830503790225085385240307697049255118938205112346739840170751179620267092564185702386515162702625546694284388693352447089968460481938865200841359114535727232106361139202104986443382860628299912853494218487357989708734250075838451619175202472459757653283077110296618994359043528414496101407989939702827466150477359316418414303344401696926464685877026688386107288684488024597469140628650391601163380407790686159665460962390083143070073042068967760667708905161330302815186622524023065019704085986586536339635860232168531972079358099396968269564310988887257888389920383785251862654185226146967190390133828420354478198654097911019132204930531948266203296973885058679700995553782221432397666630140202877839909101471935884287442118091594971233919733854629350813628361694599954753613605542406126318987668759784982142105197512179517908847403342837176465729242867604069351562250445592096753564017790010034604715198828195846461966596173781957326107841832425413147830008391472633448025206452159670715274197644227788218883948285764492975910788800161079808886022726685299765507316815016355685894996727404412225727194407607703669959947832652344107772853834245919458997487383074805117813036987031160771752411175939240936629567086161752654164439226125332216455006756355909143514298766290876116553498568099553568575781030139991654529461601466435842620401038000617810564000752510370097968657122663393351221426410645884908014409342106117246430994866383789064225599085740929087516313488284833106473926983944963351308999649418585048427684640854889333543699591837059999117450758156529006765231974916155147030270488704716571942802937569961428425526667689009541951541595986473501201409776516123763891205188926059012806620888320344907700187077460477527742430038817099579703415116689547307352835377227965850145961165776956775657703825954193420657221273952298091117293875017574429052197953063839133695445009488533777599470926492427993350670771051242257077291678886050646417177513174770151927833401867814624388133380173415311367358027484390633908899585637293622164155521181874776114244953891529659442291572452470971805190411410724984986103956533002643108672722805522352302565398846904662940571633896586953276161456623015503335317662413128799077501903148503785271183557558614424252334086866208849043661855896762860855994764902168089789238221429561289529067366476797277262340498724568712469777621413452648326370642713025797373611747694071328988719122862469067390984751261055775800844917989279462382911436082929854682254338338556508011913463849065766874136626144442671711875583545656178745942270847315434776926263202075711569833791585411504522304060980583424369091507796551452288404984064493257991691903591417552529319122295436576116940010310591392260663019287736461533620343029806087623689975515015258256026875006277713110147285850392992390423365455448209672576377165290498802622803571257622726679104387202496826942775016170647433672923418430)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1399390646507127887741656013999324496018475]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 44 s22 15360 (Replay.Compact.unpack 44 15360 802303607174631601639324259440116808198407753891056105662899740441960911257440093258821686136120128109442130234396960724411076988000356815256619173096100441027694904530268679225953393215485380354839140303434607267239911254112129924781356089405)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680659216764326225755105050360672989622854741917696 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15403
  rw [show get s23 15403 = 231584178528552284187732611680659216764326225755105050360672989622854741917696 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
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
  have choices : ∀ i : Nat, (231584178528552284187732611680659216764326225755105050360672989622854741917696 : Nat).testBit i → i=28 ∨ i=44 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680659216764326225755105050360672989622854741917696 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680659216764326225755105050360672989622854741917696 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680659216764326225755105050360672989622854741917696 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
