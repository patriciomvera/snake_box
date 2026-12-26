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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 6493974569610265067656)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))))) (.fork (.fork (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 48930482233367) (leaf 48929945329673))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 101715094462613))) (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (.fork (leaf 8043618172539944263818) (leaf 51131384569877)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)))) (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 52231030431767)) (.fork (leaf 86441664369572614550798358) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 123705863954585))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 28040029822979) (leaf 23642117529603)))) (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))))) (.fork (.fork (.fork (leaf 55528088969251) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 1368103))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25841275035683) (.fork (leaf 56627600613411) (leaf 56628003282983))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 31339370061861)) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90067113590792198824411146) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 8633859947400709554314) (leaf 103915728511147)) (.fork (leaf 130304007577771) (leaf 103915460059301))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 131403519221927) (leaf 131403384971431)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 62125695688745))) (.fork (.fork (leaf 62125695639569) (leaf 97318524526737)) (.fork (leaf 63225878454323) (leaf 63225475784739))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447589) (leaf 103916265447573)))) (.fork (.fork (.fork (leaf 134702859493557) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 105015777091751)) (.fork (leaf 101717107859607) (leaf 135802102669463)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 66524279021593) (leaf 94300641436780481776877592)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 136901614280857)) (.fork (leaf 9150449853405299277976) (leaf 1531963))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 103916399583387))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504349))) (.fork (.fork (leaf 68723570860085) (leaf 68723570860061)) (.fork (leaf 68723570810909) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 139100905971885))) (.fork (.fork (leaf 9298023808194401697948) (leaf 1564735)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 96111964126363120197550110) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866527) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 1613893)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55530236715013))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (.fork (leaf 48933703852103) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 8560262142083443753096)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928820162635) (leaf 51132458688581)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 1712209) (leaf 62127843418129)))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 123709085556881) (leaf 8855378520966094717072))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 119311307415701) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 65426915254343)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804116066455))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150562459341049888920))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 51133398294557))))) (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 139103053717709) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 52232909938719))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612319) (leaf 1843297)) (.fork (leaf 141302345490653) (leaf 141302345490649))))) (.fork (.fork (.fork (leaf 141302345490593) (.fork (leaf 141302345474265) (leaf 141302345474257))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 8302034753247350751392)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 8634112179769926238370))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59930162274341) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)))) (.fork (.fork (.fork (leaf 130307766132933) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 108203214782563847118798886) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (leaf 136904835916005) (.fork (leaf 136904835899593) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 1925227))))) (.fork (.fork (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68726792429645))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 1974385))) (.fork (.fork (leaf 62129856946225) (leaf 70926084202545)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363565))) (.fork (.fork (leaf 141303419347153) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (leaf 2023543))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224719085))) (.fork (.fork (leaf 141304224719037) (leaf 141304224653501)) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358953199)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70926889590897)) (.fork (leaf 70926889525345) (leaf 141304359002337)))) (.fork (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141304224751841))) (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3178765)) (.fork (leaf 3244301) (leaf 3326221))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3358995) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315)))) (.fork (.fork (.fork (leaf 3326235) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3178789)) (.fork (leaf 3309861) (leaf 3227943))))) (.fork (.fork (.fork (leaf 3326247) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3326251)))) (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211577) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (leaf 3244351) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3342661))))) (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3211601))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178841) (.fork (leaf 3211609) (leaf 3359067))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3342687)))) (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3408231) (leaf 3457383)) (.fork (leaf 3457387) (leaf 3309933))))) (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 12080701492) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (.fork (leaf 15301927012) (leaf 11275427880)) (.fork (leaf 12080734260) (leaf 12885426187)))) (.fork (.fork (.fork (leaf 12886040640) (leaf 15301959780)) (.fork (leaf 16644137080) (leaf 17046790270))) (.fork (.fork (leaf 92368640737296) (leaf 105562780467216)) (.fork (leaf 105563317338136) (leaf 116558433779736))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105563719991326) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 105564391079976)) (.fork (leaf 13892911144) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 105564659515436) (leaf 105564793733166))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 116560312827956) (leaf 125356405981236))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 139650057355316) (leaf 105565599039546))) (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (.fork (leaf 125357211287616) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 125358553464916) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.upC 13 0 [9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 24, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 4 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 27 1 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 1 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 50 1 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,81366276542476,151735020720141,151736094461966,81369497767951,151738241945616,151742536912913,327691245096978,362875617185811,433244361363476,327692318838805,433245435105302,362878838411287,433247582588952,433251877556249,59379265671195,332092513292316,340888606314525,464033908625438,340889143185439,464034445496352,393666775060513,464035519238178,85771840229411,94567933251620,112160119296037,94568470122534,367281180872743,376077273894952,376077810765865,499224186818602,27651248171,57720213549,62015180846,53959954479,62015639600,62013018161,178140481753139,195732667797556,160547220000821,195734815412278,230921334984759,195732665831480,230917037920313,459649822396474,477242008440891,512426380529724,442056560644157,512430675628094,477242006474815,24430153792,398961164933269543421546562,58794086467,63089053764,55033827397,63089512518,63086891079,34536232497912903700553,178141555494986,239715280654411,204529834561612,239714206650445,169343313154126,239718501879887,459650896138320,521224621297745,486039175204946,521223547293779,450852653797460,521227842523221,21745864791,25503961177,32174977212080062009434,208931102888027,261707661021276,477245765029981,490439906529374,472846644777055,543218612277344,490439904563297,543216462696546,208932176760931,204533591281764,486042933760101,486042931925094,490440980271207,490440978436200,481642737930345,34536448719079703908458,525629111111787,543221297156204,512434432610413,525628574109806,508035312357487,543222907768944,525628572143729,244120844341362,239722258862195,244120305373300,525630184984693,525629647851638,525629646016631,31947657336,33021399161,31410196602,31409672315,31408623740,33021464701,31947067518,31946543231,31945494656,33020809345,33020285058,33019236483,26577834116,26576785541,22281818246,66311590023,67385331848,65774129289,65773605002,65772556427,67385397388,66311000205,66310475918,66309427343,67384742032,67384217745,67383169170,60941766803,60940718228,56645750933,302267762492004626020765846,274910391472279,266113224183960,266113223659673,266113222611098,274909317206171,274909316681884,274909315633309,257312835670174,257312834621599,257308539654304,547622564827297,547622564303010,547622563254435,556418657849508,556418657325221,556418656276646,538822176313511,538822175264936,538817880297641,279308438048938,266113761120427,266113760596140,279307900653741,279307900129454,547623101239472,547623100190897,560817241297074,560817240772787,560817239724212,543220758712501,543216463745206,279309511921847,274910928015544,274910927491257,274910926442682,279308974526651,279308974002364,279308972953789,270504289996990,556420268658879,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552017925607621,552013630640326,4107749085576597704,30507002302834934255472677865918665,379611858025047785011482827,33649887875507965694157,295012731564574974149791951,2525699939344351588941450088657,295005647204103767823323348,311907879299243541086212310,23909610725211147210967,2416152793,10469216474,36780085468,38390698206,40538181856,44833149154,3490025700,7248122086,11543089384,37853958378,38390829292,41612054766,45907022064,129756600832241,116561923903730,116561923379443,129756063437044,129756062912757,402469848453366,411265941475575,398071264547064,398071264022777,411266478346490,402469311058171,402469310533884,411265404080381,411265403556094,391704363136410020340699391,391706724319651455163306240,31289353326164871090433,33650536567599693697282,394124871286943072905269507,33945864629959086248196,191337842970885,200133935993094,186939257491719,472847183614216,481643276636425,468448598135050,472846644646155,481642737668364,226526510551309,235322603573518,222127925072143,508035851194640,516831944216849,503637265715474,508035312226579,2525699939344351588937154498836,110874169623,2476177510334501902959958921497,93181881081063554290827707446968378520659747344672,257527913381994995692802338,2079965361398734984301899256100,111947714853,110337102118,111947911463,102821105960,110876397865,3733767402735228284338795843882,20203726429766389912307142815322416,295012141304800008190693681,25475964284228668315065503156441396,473913975381508598435877173,2476177510334555939557612818742,494455678061052546466844984,2416735834053376898483818205497,2060145022143449308805405741370,2476177510334592010144664064315,113021456700,116241895741,301056917940763964056211775,24989077512599129068293972283920704,2416735832577565334771339530563,461828554846805749273661765,295010370147117758516138311,85080409585223917500413821525277937992,278084965896596592349352266,33650536567599694778699,102823137613,30830500685095895032031022117589328,102286266705,113023684946,102284235091,2436495720376259463441191375188,297423793991242605182685525,28042366043830084112727,229723062631056051436032344,478750269027835068952154457,308304126367774272855937372,2198811231504886504404969623901,113022505310,27747218134252147839328,3783299521305122794240196153697,470287788290532664729211237,3367337156862788469287586763111,470277161668759962972721512,67797605706495997883648211980384342380,301055294375075096216506735,24015571433298488652639064568369520,105505788273,102823268722,461828407236833154376339828,3763492480381354750471275680119,10304702164991478401066422056653178,111948763515,28883300220580992939598538756723069,301056475002715806500065663,10304702166201142054406405964435843,301058541308290038167736708,25475914766627096899847914416869765,3050424501049752422387882791302,102286004616,111950074249,4129922732009881355041239863690,102284038539,3773381483992414502928971338124,3525797111177821447951515521422,37634727005355653271951,114095002000,2228539926482603772240298643857,3763492480676610742045981413778,284125610047548079492993428,3723878399419406515654096589205,10385831768338971542009828030419351,101211345304,2079960525695456527984223687065,302259054529800367040696732,34536232493505190302110,297430878405763610013012383,3050428136091370625695795515808,2436495720376259463441191571873,2466273982050450724810612576674,36749283289814641971621,302259202175839138057359783,37634654943360616010154,114094805419,101209903532,3763492480381408740881655828909,555407955806749507813094831208873450475952,36602664210315653419442,101212262835,3109780340941191454815375233460,308312391481982579375968693,301058836456188620449812919,24989077542822864908519858592584120,70456386216624323759461067773664432572,372358007887384040822149567,461828554846790351815905729,3050356800613450062417428124098,30992789678531565876414272769593796,30992789678531565930457468298039749,30830530399284500837729454481379782,30830520495764186554687255288385991,1938453072505124126963317885601132298506697,479948568225676996370371019,70452816175774495827795735522111001038,479958604479581744309408208,70457359891139638563532955323616924115,115168022996,116242682325,3773381483992360453135567294934,1938453072505124126963317885607733932200407,10304662541229516724192954207572448,73112570400034631188710815710216786404,308312981777792938081489381,30506011848043778176258150432543206,461828407164757958756635115,302259497341767518455140844,30506011848043778176258149627236845,22716853402797709424417319644860911,22717170333583424789525594194350576,3783299521304960605267365433842,2416735828444972180940004954611,295005647204108173386584564,114097164789,4209150892753042071183292895734,29856974740725743986936139279012344,115168154105,3119720129029576518541408604667,37635771961429442105853,2276058375216236191106173731294324200706559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4954439779308660767009117043329900020769219844698750858740613584187565675666081117404873458931071284180429702020176257451767299115784895075361764396836814813217153564170846526819224091865730728471454317777203485174127973348243023781345219631449416509122421484150744537277028579188109392176028124173520381215375164387493950421911444426071681522093981171064271397680891009801023028813408287126293476633933382449356546743481912957728849966129128690391414021219492471551672308475850993858162805043222301303472457844327268623585181996358593566430676188513062003454468622204045300412531024606741164699561330326343567330867911829921820976767889294015698605358185312490959785975993616382477491085190575905364024102498541106253397949131660954049458244267817636323222668929523063429265659135044262168911367843015196480195599378426638451341727288909102453101949159940489806521514838331778273821914110665508053965799184482045083902307767819070062091593314425024019552150581405669717286275445970448863706610901199232445814189602018964552804934596448920099413232416146361769681069722988902401465777988448247712363893853131713053935884097389189214263650269395268071850468589379189083146104623552860051538582707147176887671181418180310031352927465707646113638003198331094068428122013603245221243012039373062140287725425444662962035237065941903719993547230426978841234822304430018396752622490460124634407168066074451235045817502261508520090369941080768871782042281300064974395095016943626694819172395390681268333420668690156342458133479026338086308177547242561170872128139475820308131107970551958815974878886365515489152739239876796261473404311545446263789232269624841910544382306355354301638935425542905905882667866048922103149152998671343214657022806124535196873662888055756261808666600800136426945478145819468399665892526241228822880731127758984021741527085256001794860694965164025252461098093873286168112427898695958821264968479707769451972888498914102278315694405752041233182842099374957208359183968275746653935829922586881809077346660684790830823545016647555517632422986995253851394147647431306086762480307672041780776642318812663786377548749531259853505531725877211680849656959122451091499725239099767438937178583180654670195647849911297679829410316221167718485809637772452947730273036156503259539667769295114726437467022475917871739558397553520353596638100226747013314592610455537946011752056584730344334163480927381610302707960253679850711636651348869778149135039309759279052833212972492519495978260655949437251438582262063797371075853235634539481832559792177641846675918109736579537440525046280869146497088457557633853859448153491846002145786414693508403771603646449770378312742675830729390441767063274164222366367601439066251347702587187286126141285323185825638076529153553313525479652677541620503006435481053962072431540323152665961586295731728476474608704119683475622879889478474204207333043111633110339938075441609901388614469063547463498510742787198394470169780061339869726544336477160838897548142957974414418964174217789366281906387989730936823586485647070034779855138331876218140348076387273038117979116154214966662541519798463583684522639084453976002067703874118891753359232723393576172121405344097663814587860603611931187403319986696217262235890306014944006882487841538720032105545263737250174031978291286115198454685785490577354215878068938352046231654582358379484574104167606568636407997676177406262352471971803142416904782478381466957460279033599012685690954792837289352046745718148817451515943286647767009367258040379082860932418882206852718940794352697588644716183156170282127482251186415641325082881578646482916335936896413913313919194047342046336246113385320965589733006752030547796105843361312589729928326430613540764704343097918000981680383906228875253147161609507876520305305430746731457746847019632861500120481856832393866900052729548119392280638599863395546047924567935499235884694043886403893597383474192306331998057638304768089547801812474358622192801069459035985164343328174628484185261001004127047329956201675130896825558800250473220877493489225914532750588630036529270510318692390421958465134357570070639783306787533521619166722877470879003201875975107196248733592311008503459924807613628939633781895082513280463082791505660514103169262604851706577058214314319079976268030534515139853724602594066010475655566808398942295043718104771429585752490754879520770)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [27585315141253940271372237661835783,3723878398533908723922275439115,3723878398533908688737902825998,116242878991,459410555597551108461859347,22717170333583424735482398665904660,3763492480676610742045980365333,102283252246,2436495720376259463445486866967,115169989144,3773381488715303467134850044442,379621450313938518376616477,696981374102783336583550534367036677165598,85080734083956028483959120700346536480,3367345621852282965716307153441,3763492480381408725488492253731,3763492480381300654490599133733,113021063718,3763492480381408776077034000935,36749337333016075899434,257527470516024240295744044,2476177510334501825987165655597,305885979580639835958940206,305885979562621034839183919,113020539440,110873252401,295005647186089369313841714,302259497341767517918794291,2476107384224474260752938897972,305885979634683029876970038,109799772727,461828554846790343225610808,2416716485041508486718147039801,3723878399419406482655862362682,2466199027616526871086307971646,295005647150053944082469440,116241764929,305895129976429694563029571,34831632655246777520709,3050424501049698372594478256711,111949288008,2466271563903663596975080739401,276877368242553078756577869,297428516934256594264887887,658865096222756303902391921652823510094420,3723878399124258614864468775511,70456386216624325530816945786311742043,32470161148251430589025,2228553225847625515833628430947,454574999821002989960434278,379620269776376397172642407,696981374102783361978372380764608531010153,277154422952952319776017004200585204335,2436495720376259463439580762737,19959772940113096557003625862894195,28337117550869238256245,302267467254038449236808311,295011108088938300936131192,2545476756236518946122540257914,33649779844097590301308,20284846164662158320711406885868159,23041728536384761322409794609123973,3793203041324257920268679123590,4540129834176254600,23909772878986988360329,32321614270791040504459,3783299521305050712447506158220,696981373615698460698393135481845781009038,32026394321216353145488,459410703171527897864082068,3723878398533872701722326569623,22717170333583424789525594193957528,3773396000105323967916474634905,232141208409159846461411996,2466254643221995685269370573469,2515784337298990773607721865887,2377097571032919215550838608544,2377133843235266664079709704865,278084522940520851268702883,2466258271770738362762127217316,2278072040624667082946726859429,2466254643222374073399976661671,32174472690159777059496,32173968282603196322473,27451601799733551108778,33945143970446965805739,34535439789602838221484,29517817271173190390445,31583672463447323906734,29517817253581004346031,30107896891158669955760,31436639013189729227441,308303831273912288226480820,360275537912893099765469877,360268454363168795297649334,340930363831959589640278711,355439244482743809409618616,423142632912737698656752313,423138205676134613663027898,308303831273901293110203069,253902021312832249476518590,406213243949297436000260799,324003336069786156507730624,297422908529495076428681921,297423793973223807016080067,1257898213499540007081870234308,1257898213499503969488221246149,1267801729533547841065361478342,30911660032861337989466484223644359,35049271596843900279592537636475592,493256788495342665231176393,493257378863210619048628938,4120007120223468589941995541195,4090253029095270880087980479181,4090301392622498481251604566735,4209138803052015969734732485329,4209143638755366494641562391251,113023029972,475112864947218479671546582,475123491568991181428036312,106578547417,106579530458,489619974782594029768020700,489630601404366731524510430,109799379679,109798920928,109799903969,282920816586847326348251874,282920816586847324200768227,282920816586847320442671844,282920816586847328495735525,282920816586847322590155494,282920816586847330643219175,2317699420803901034147696612072,2515777080644479565913584046825,2456355958758781312716815471339,34536232493511633539820,30255578934535570723565,34682797512225863111406,28337333750042583896817,28337333719256258319092,32470161148247404024566,454574852247070182097588984,2505892906980683557664488035066,295012731564541987458781947,295012731618629172310708988,295012731618624756815860482,285340734711818994744169219,302264663006639271734514438,2416735833167861145145346495239,2416739461273719756116578145036,162184964378319168934655794120283394833,2317670402747001198388252250898,308312981777792936201655059,30831778316589461103425851427263254,302267467019816075650634521,1377629194593401295419422526826369738511133,2416735833167915194939288752926,3723878398533872701730917552927,279812878904908069674180437794372588322,2476164203885642158507327034147,2525624985795799388758018593574,308312391481982578569745191,93181881081063554290827707444311542904916338021161,3733896767834234999804323107629,2436525944407211570107343934254,264782796933714012697236272,455783778066684812883104561,308303831273901288814613298,295012731564508993519981363,170825595427642525089939519466132607798,2466254644403037751711425893176,411048357058066173695497018,11107099725437737976175302757412215103877550910,91546620737,3060342538067312729345789694786,3367337156862788462685952021315,2047364697973484414159784232609026472022853,3060335275214119078536250463046,279811905220486822755186768686405522248,696978715322273223973710376501422668944202,3763492480676610673863373525835,102285611852,1230588659522195703883435436974704009679694,31583672470044662272852,2416745504574418062178744144725,2416730997464582686614689026902,4159633292952730481638818845529,244588337076039802588686110220977738586,2436545287220307378776486646619,279289906678997778231399261,279289906678997778227237726,28337567983399742739296,2258274672583627942038855619425,1901697160333869913147228951399,163513705180270131314024230653755331432,549962108708018707482251286044621739856745,2831207078435629273957365194288829333488541094037697088945022076579451357284733812,32173968282603196486517,3060299007143878265346250642295,36306615475246240863097,286549955535177423356171131,27451601799733551272828,1257893376615039338133994115965,305890702469599640033039230,95841588095,3060328028448395935792596390784,3723985993964926174641591161729,3109858921414632362678089487235,3050424501049698372588841571206,22717170333585195676965467746669447,470287197976725500236960649,4040787420632753455921579234187,2287986436843855914930518725516,3733781917667456045622029194126,696982703330828670540887690939094566998928,287759176754980183470412690,2069121502376488532258625379062502541661077,4107742508908417942,18662045389796671580519756151657367,295011108088942715088802714,85080896432399607344587011642351162268,45677323562231731524274072920384882694458347557789,28337495925805704811425,291386101481450518387626915,256320609110236663533704100,2228558065830944903022669632422,32911838036754411623335,25475914766627096899847911732515752,2337507670653596706381431477162,696981374102783328122250460749541778822066,295010370201160965587342259,696981374102783328121069797064632454517685,2228552016921805888008971621303,1328615238961551985241418645183443440243640,286549217611371284277498810,1388516896887678726222996641882120607732670,299849025210844260129280959,20365995605281247586097345128960963,1350403942564537833399225782042702287705028,276876482852898336196400069,164178806342241250217923298087833441223,85080734133499023252970383310096470989,144902403888464179111295630985744356302,15578742729772703643040896451089361,143572851136438699122156981934696305623,36455018197933184127961,2476106174708214709577570915290,696978714185903634628921937929201616294875,298634195694498312483771357,76332696027358731559641257202510552594109107528916596548768734,3377240671421038765167847543775,297428959638095568348845026,24989077512599129068293971209982951,286547741313379242513241065,19797899952564673418709661704131563,696981374102832883207163850541287111136244,19554590224376052361844830953804789,286549217611371255017378806,3109856503562993133419739550711,83764784482056561583854031221101366103807784495148991888167935]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2402325787173701919008889235044087479669347861997606533628141540601866468689353459153386354447013719719680427460951627559659149572111984393711866539970036970152250330842572810208085418398237339446876864460564914191505050134928507286192256163202271245270250556723352705981319806880248002242572194672119831614847263502780640586720844359347632635298718685072528991802152523445895743652985901300859203238972021646092076572289935770544554721612462678553680276294288722552596130442926308371545656189247259308115401905137923892175525333232454356956147638363000289572378205969262804990093787831819245477356093594886279902222171457458395460628935864083856098323773468568856730201478340808099359270546102973196654260408668754160773537030053042392361762220830061155653161375215155428625058735599307063819089836747344808762407420679542323189678253516287801123436296997933646715421164601450414793365628661578566859741928068069589058053681557919523433663023662289175085571779616392925770230678969551245348115152664388487463691634234117901771947714274359168630385448590680248314856256690627833340739650821128848958367560756560345361048733260047123028528982009428579314435983605822656143858477912593054439919109000406417786082587715309899418416768825189945996061290838225275325904283596678827567074002231991342392356167602527464819861979895168561411932511515638264429457044750376586163729492839772176641831586183278662516093393939177267738025889851798203523595728194290606577026109411990847179580939973185134530956085727562022038004140422146264718397681608332137271943011874707929746543519223439552218041041759525466888121811855861274664514088917845872314180511313286883565103447578790971571832045589304294214851653350266984738068779577675062284474665743995231411533100324228651126191857597817939673597358185316457037880899563614789576711748614991585521817054940436528201044681048457202349783732941051509612091192940462285683753687488458701910837189099304941845958699962657189980341166806257456380757780953479417043893529520990496168419184410606464713134726357495799146179011816887012514577761906570633365829053405863741107288541674995639490943528061086438133525500740893256134208986481889714822720730908470021640294843902390302783488854169093481043563011129863894640346396079375017707409231845972643265626536684171459910649073399239306184052351660268258105179277161661074123065745128517049882182158241529017094861583384363752573811970749226563911779798202948058702177236002508320384686982677101147350088061403955069629832996500650322673563490430233985052296359747826629393122352047045798307672606846473505722839595128810413168074560385677053054551416798270686606833687192899381057329091960426148390029652573565751556178006002540050293645789524294791489605220465645974542755029384704778734846648605043144201235488181058426381250988380703348979132123620300487101084614295239615409747869695554278057282944796410403477167367560862435078911758728620675398351312714332837332084843776939841169557314935250978747474134109614697908318930901256164495983147874814525163650127700779315113759038082366996912095878582717212277653611183596214604466042367417216935214709658136807085129667151031620410313742183397985671096699364248651360215988434672707183296725101946703740573927059808175978120712730460817034175716203134794459922829800705800413672177023908939846791142238220909786229322235482634594071847484547915890282479072124381077502241034730435765765798788052156995879046813980965363452632554831680789106037499733635173143534947908284309233590360186566775432091454925881785102318848925121680773376308516630637097879105394437325811438220457231664183572087557396326389599763418235936678544443465776718363647286084130487085095049952114766854667280368491091479703006731641611067798353682152624534892937344741668939597830783388144792345090900016967719691851666754517784796850520684568085060367324775015645721671622340019439605738951513411938317434818476708495696141993425102359393927664501212)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [28042438110221288936461,214004663324583528757728272,227305653569584767202825234,2476166622032429292946103637012,1361289658887129440048280389664088835232792,1285060426603059688532029074533869735121949,295009779833293012843762718,85080734133492979066594167933251490855,10259567935465819284932778208618743045472392234,3060342538067312797528396534828,259947093583189105867265070,2476177510334664067738701993007,2436561009897618968197820126256,276876482852898333780481073,3836152894397205858900489783390719197829010482,30992789678531565876414268742538291,3050424501049752422387882267700,380830377250577804051321910,291386101481408735602807864,301058541308287839143498811,3892234614885201898028365321277,168167626213903181131345639724951934016,3050424501049698372587767829569,24989077562165678022353925388407874,37634727000958949561412,3423140386208715846,37193104124854432076874,10142403264407387126731452154418251,1238086335987229873867779773516,73112408130840983329384587631895942222,32617194547928806298703,305892768649057679571948625,305892768721132865795920979,257529537037775644066321493,2416735832577565334785567102038,2278081712621519810338830160990,17525824341162468728607610947966049,261155133526676654541411427,31288920883831541240933,20365421138231644363140675460994151,152212184260115939220660529531593954409,493260478438632557954405484,30831778246471320627713809648096368,274454203490631046900323442,3525804365175551058874964513909,34535439789602838320246,36602447894566155883642,232136189759849295519192187,232139437269527187453940860,83086161844304760256977487909752542338,3050435381382074904257051628676,1901671769201714720458137408646,10304682343441378528099473394308235,2416735833167915194939288622220,1355848464654430051048671629087049395475597,3050387024349290319090063021198,3050387024349290319090063152272,3367345621852282959114673984661,36306507388855183971479,479958309151519384916858009,297423794045288006176937114,302264220284781517201020059,391706724553847431879595164,305893211515041631793321119,2228552017807249618943145874592,31288416254140858668196,302267762492004611255800998,275661653210286653181662376,295005647204103770776638640,36749301299813494133943,257528356446190115056555193,33797732162838648165566,3723878398533872664338930373828,67797524626382444011397843746247808200,3367337155682124784364033807562,20609315192253433193377055350199500,232140323704228161607472334,149555675508627120747522684244203803857,1260165177169609706096111527340017896493736958324053208,2545513031981398008878019089628,2525669721363427097910100858082,308312391481989175639512294,4090301392622498481252409873639,475123491568997776618755307,83086161844304760256959469112122807532,34156845574283226997105035301393648,10385831803404314033131170755810553,493256493401476282554914046,411053226980487224038823169,76513318146,249922448552426884191353136115234936071,34156845574283226654767691946824974,3723878398533818590357076350225,5575845161403293275908102450942037030537991477,33797822254624552359223,276871759909884328860095800,2931567749578026543114636858682,20284826335851861729320266833139005,85080734083975374691255843334925358398,22717170333583424771511195684869440,9244743501107886287295524361774664081632241755830385644869,307095494705136548119057734,3882326258719940343936451810633,305893211316826068484101451,30698553024673011176782,2297888753102746234897924625743,232141061844209301687637330,290177470341320526220236115,33945143977044304172372,307104351286161486278301017,232138551969926839619196250,232140766624200333775738203,4594082886394811740,3927605124642084189,35126834603619243169118,31436639006588096058721,37340461887071689807202,1901671767873459075158502282595,37634745028553745962340,301056326888280691521787240,305895129976440694243202409,308303831273890294772241770,276876482798848542256010603,272039746358481350119560556,20041358196074371364461795717682541,459410703171527889005483376,301055737187024657055356274,499298908349725261288805747,264782796915679820830971252,454574999820965605759784309,411053227052551430178739576,2436495720228649453464509322617,2268179400643084937144448980346,3050430545678850488933465331067,1257893376615922043660958733696,3723877189607999037300553323905,3050430545678742395942117086594,3367348035571725408464978875779,4129922732009214690340228732292,3783298311641415384663353431429,3723878398533908750318340183431,3763488853161210071018967537032,4090256657200985375872209491339,8600633083084024112648552952436108,20852654580225308662357477175203213,1355839158841326767592127601925615356220814,29856964834787577992600490628912527,10304702164991478743359784409109904,1388518230010332960713868485348841427572113,10304702164991035931339861804750226,10385792185695836269885367168308628,25070296340730316931745904729920917,10385831803401509677656611004126614,19960169089388443691848181800867223,85080896402689045958097187395152942488,83086648750910034172654521025814074777,85080734143368688774363780433075672474,85080734083947566003203784101304636827,169496691514600756586147933799960253852,85080734004719403193737504735049455005,80427705813114802182217774076443366814,77102688553871819059429653044181702051,124232813523199499542396869181042300533244967458212,1248192555934793988723529972610682611881254232887858597,1017711554404873293105251045721857102048736365873599910,345606332816849276606123645024499533063876019170002893286323265098115165918631,305892915610443749014705576,696981374102783336583550101968689449014698,84416119897857997621231704809455359404,226095842306254599969641901,10884048715314325628384766451984207245547148721,2268132247813176961412035646898,305886274782577213576648116,247858868476746543513343414,2337514925536680037839022495161,1383067065512425200060090617695749386802619,276876482852902735050085821,308312981777799533271422398,1743228743095197694121862141379,84415795537755828520043395090938598853,2416730997464690779602815686086,272038565226472660842091975,249913362864872139486688504369450325448,2505874764828293120124231488970,430393531643407235837728204,305894244640800547561444814,19797890041790804217986280237176273,296213834703536110908839380,1851340786573205404646491160354512563901910,372367009952535204732900824,1328615239042711351141929650579851876242907,2525695110135119790055116445148,3783299521305050719057461843422,11374665109683054191172298726102713861836641759,299849025319003227543573984,30911541116865416832086569659438561,478745840980458690870121954,696981374102545613409348063619647491839460,15578683297769009288208008463947238,2436525943521749829174854391271,276871169560024181851690472,232138551970034604643980777,3733781917667456036819493721578,305885389230764286928852460,165508034357877941549763662685065450989,142243623378374542994087395796564579824,631635859755516942799583328910709858899441,37634727007558166058482,1128508728162583775304629438693196298901246081485018613,2505877187107439153046144161271,299841940706251253621757433,3819448340680709627,275663424097700137112966653,275666375792860923899844095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 78258758553743640293503948328914502462312697504234384588326593637388710993379589260420137174045714454106022242238358661590711722387120342857391892168667985982453314763457163272735050854797360564286085217307605293949655720147434771404113073419135898071899735189341218937844640681097981029689102026800005932325767230194352073641043080093404797783415880920280622348719621446498002377369925735639283363165189800735485038286712648982033422111797883417064229275472409476879149645805421675092668228662072373890986296705501268465461260937238708447571352078766303250163430135558721575606284630543884605464458737663964146602141465865293953431611836544883784442399712343922411707496752289789122386574933742593568336537304293559579221404766727044871535346525307514587270749179664365212501631879372646569351364286840394147976074299761479183339012419714122206558031990320763869045383700119806275663819427595217508960976232677717887283596012264828243827364541758827675709299712252205038757928906510242902226407178591400325072160539584542094214159587686507438565943710042669315476731507076333578177721046011526487102524236960294935428744917784780084024599645586623350079461688169369755179682018091494392574710514794815453147875401136277746851628178692079911039529516114675986237595574205487792740109133573905961642800474790674508927752802687772870310011429065046024435652200829780454586709030412211218968869853644174458396993523218159180678332283689262052056577456166845813967715076625426709233474033313789396953497568411153161939787738485571481227779339819264447754370553932117552589022964710464041361697111272885925595262328739783192908002856738476669945783470565493951901839238619941313555254926466679700012676247098952411280083838876986068374910585649721329695400795408523488855317966806607541275958011095119358068153639438499901309901118284239292026139539728403546881536576270501678511576200132737959628763527709055739542350779800665330751074935458788576603536411545259280514824863622820878934346492804619554952719918019347430804091532739220952240030418655853459710101125404914056334417227181532522373577673942924844822656667619865488783586343601633104910126440874102668730256347235441842680370610372886603449406135204531987830025681351058671980788924703057101585000755830148403793889857929999925848399082082079327119199802212685225134666857264853612928077260002149168318310750830821157428039708487563100673593129040995021506283832921601730227144660369020743284415555892377167650372472527439370336983740959835973825564153022762405967128189751021458915300684632361408746218411860923419077974342660802286161468371987107698544782203321369700872304783429678295434595082114254370345043752745156305353854680628278633493397676741132012797565983213082088376746175291815466425840177906640004502096787458889800603335366783072059760909346468695799388842711542789851448257845751167461846325050539230726430620030995940624632043573418539467700032552736620081701486776292670060025745121520103515806947352087893255024130237385293319531335460673883918816837382046471379932244574298300809511956422363790274099076296572205722567019529747413389511790699176918360649019379642823965331836989827583019616103214103957818749565597498707590598381006773619583729053953191185526911929431337806872805869268691269423256706639359474445121273234380901793704254399919413931801901321234105649749578662928585103792995298149522876117541016764785247516115507167260072514687900033506436791977009751139110020754233973205510999760348347087577742528845763315960090090060011576365975977581010767789867284055345826503147643767234850140792625609262197083813816224296880662525020529270755054554779774826455104062727515812145585084589083102519292533946070990263623060251858378672762212968578494112003910684130524188870334610096539560252745655465820800827826389736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [275666375793045653396035072,20203696714369596246749858442810883,308312981777786339131889156,3050356800613450073411470661126,3050424501049698372592063321608,276871759909884336914470409,301050276284162521898817034,2416716485631804297076852037131,1388511583788808407550309123528258266076686,10304702135967960400221123665073680,296214573077765996479419923,1339504275108472122020302664357401525589524,83086161844296297776240185505529599509,30830500685095895032000235791357462,20284846164652564932834603175613982,8563954436618376301135137823358614712854124096,163513705180270131314024237252435711607,166838235523039387763835508649670710905,302259202175839142352950908,1377607923699847395715645959524531767875201,3050406367162404153156858844802,301050571432061099081242243,301049538324314381729175172,3050406367162458202950262363783,3644650234838854613822638233225,1045417885457652033969117699810419135354506,1328619227943643260345179929275338797880973,89162127075855619837187561506078106772426585020048,3109815400085126236027799639700,3050387024349236269293706843798,285341177433676756256200343,165508034338052766886329406259382458009,189999819328024708911029572467102479997931130916572254347622506147823309143947646988097193,3525789855851890215112350799532,33183923690242615170442493933328047,2317700629729882789383268996833,149554783003363098046857593660636436196,769333376291936175813336646476176371327935868383958814,3050356800613450073412544403231,2436534410725430145571917633312,295010370147117773816502050,37339579100177643247395,3109849250008075445639591139108,2436534410725430152168987399973,3525783811222792113366019249958,28883349732136901950712539292800807,4120007120223468589942800848680,84415795567535306647334745246839346987,696978715322154330954464206320450073663276,34481265074602114824066930897622829,146896732600570261931059134124626908974,22717170368644487329777069427562287,2436495720228649482054496196406,284124281611710407660214072,11062498208452790201900005015114915295308584843,422945496434606279436933623067287918714919225255570734851453523927,1045415228786829455761797949068030960080856,3892315606715947087957032310745,3852701525458814919160260335578,4011157850487343594347348236251,3922026173857911161597739407324,3852701531657929866203388450781,3892315612915062035000160425950,4050771931744475763144120211423,3931929687973079256753804285920,10225384981258663176892236027413526785121436222618910005217,70157654437044745314441456207798624113733402826723,33102794100192273748222809993123812,1260188561508044655911585185355918483312165798616963046,31885849523972140216861078991050727,1045417887567339584087673761923824240170984,3892315612915062041595351144425,1045417888541014099398050326985730058033130,1045415228705749342203498732358870035994603,1017742977359196276095158683247372732075721683496015852,8564166801397063399298435805408245472586569710,295009779797226828402890736,1901694739825431200318865020913,232140471368281353145554931,168167139000268227358391328685714053109,2505822780280269995710466758647,1065655755550362235681323531678434421220567093067388924,8564177683784798918624673400602329491743905790,22717794255363224567140947824515071]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 134810441351501548532357058521990925010481726184410910621879246281439378175161576386171805729655985349094083372703146368836670843695676078626407292828950823701607922525111001621058745415015462328036950087036779240311171598531540052910407862712146308222525042088013762350143581665101447899336129972302665410125012724338662280115688992259699726523308371929906344371468684810296104377224008956757793402793205323455409290906117330592988758660756322818834568566155063119100445798232661342509147297707833356515144161104210143474117958837521231868465294891658081007813783073934998312220487862370205764462463920543674330533212219697077493232413927234540389353688251395488612062083070235800888084272247539463837119332291211568500663019110969649509426852861654154039607137270980041373761839918954931479572937460286266646867468133053303626913154164530127106556460310621620341231881223164915016266429550736254699739896308381026125504771600670196762097865452120188473586632750226706535303316238824229958781505655582126136780822387391838989785736771478635955930987181592511202217518032429578366640267100728991432559697676068920360351051093515185053611056255676376167561473940294770276756645554225654152900168580699513230382505515806111668350913883471176574063569052439685414645955465596236199120955232184219376848393536198701545363084503544830830209892200594126394967657192003242088437832625380461515046389892233991623418618807763450723684627405402252589062687535977544422558719946758735162314354021749576443058389176956310434394095027344610089674016129981414224101287178654138544771632693427541655483103354396211161548680019246624492114366828845787004414861393711721222676195542526440673195609381373303717659340573379914632277653204169977433598285099520949530165659736357949957372962739064645142357254388558175466430331435244745741630797942921354026342187641891775132697193479609926160656852374700829163382860918817033299765122535839971965206714848833072717887232405035166116852075945668798470546935229713857417463154698910441715078412599876682977405824044620312544503014495669684944553541074781567665069218654001785771275178568483879445404453784341454766935172602079873118313375364237610614469259594944360508949670572778774045034875710016111469437652780731760491346399331532419105124114508979964353723820374342582556758376796743159582225021636200858994003514323311694228398049580502268331732977371577799522481583464566811092256207774552820868650298856941764640688314899127355952964898343138811094494340611915112293624429216057329620069081881156915442389368121122225102868740424701518137403572755508823716376091727923755949844201293520682920325903114646884734535258093897707213010044504593357640072548365985775749312983537782103070159718930190109075125844805040454744369182285997586210885101350338728096398031342078724049186179210373673017685305789876118315631134301572170878672732264938831385955342126795660423615087280038992776126785851770578799767195157804401975983271547364338835161973538437874299999777952358221318630236232838116676378059210054811436257737605372875061030438088436628072320941812711171505146855129150449526771325)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647258153567938287736,232130434375680704342431865,8564041554221706822344680990775962739557996667,168167463518815840860728007309425154177,769333376291936175813336577145487771361136252042516611,3476367759715174262634054686853,308312980876996044913449094,2466273990020326920764349257864,140914070745162288867055418536844499082,411052931922660649335396491,664292329748109851069134687923989281118348,1045413897773644867344281700130785151031438,32210368003878269464707326762227856,10385831793732464285973217432344734,1851221156783989188807646457891859437590689,156867484299498984165461861715700357282,302264663042668083249223846,8564166801397063637015568182740064318328608935,85080734133488140559410610212701116593,257528946742000473761552565,2525629819728100104484328970423,10385831803401509659648809564412090,3763492480381300654490329716923,2337507670653596743769121790140,29856974723800339718382989396678845,31436566948994058131648,10385831759876343176705040727316678,20689959498930699710053617974122696,38569651987269170992004745027232893841685349340184082062940396,2466208699761007570070867548401,90989450219105611668418180277096484963632489175301,85080734054256347578266549797810116874,33102794100193749559848082237036811,4708200487250915346026288688089349791658480952006737598732,769327164419181450036188919914073364866155710562343181,297428959638095574791592207,17282514680680630446739420717521243,1355847134777367428912188948456249638263202,28383418766171363947459326296869294286323695918502999124811309849718462883,37635645818847963879844,28383418766171363947459326296869294286323695918502999124757260057120250342,46773628212513748399704158986458145880950144899560,2525695111019770718121760627178,314022318109695184510771600489297814672469715225664043453168547057210369486078661480177552014235778900803540422138367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 23703725527911533825480609878227422985103991152760183601821532955928061800951422665607832108391549772967885217866821017830952847544997446549139555334471645262669375946243915152401512593988332201179731344368609602215544300194234772494050274503947715517756978957831264982762111737685082973317903848642975647151601547000124574955549369162251890922085735684712236217077701850617781280814527367195715615364458113530233070693568493579162171813127014553356493529206828019849269761106342091167393444642281754011425062412853061450659927514550042800493931514491696399886827256360024553009421982993158413142297182913656132664365577899044251418819902335721833421072931079355732136342390163979424646927882367004548368917733291701760886757740856717342022428113239974563167800770424482362428838614649137804932849595364562091892526900413899816813632905010987809099891587310940509869153469090265425284844325011261591077405795123659392088267177167350770530473449777932496231131468515464265669757346856082497920043280570607192747591312407573169939246517000719429171123209431868311256319089592696220690958146349787290778541580152962102192696699934364748657041899221160886600609938641846547648294856465274095395354257860147121201625240753850928373769873290357676170921461176783089365268196128092692433011472396267754886313181877698459174188869199006503362010073519798489251406063893876003994467643744176340383862932741930947575384651711380747161422692478699286155606216262345571942729517587893024763780565090088179724313742404766338008092818410257067912413454795291053346771600880152210131111680057195249998973309901434916083910927762440695936571278548563280596906434040812156820540159974578519840444302820552235928023551720316710887034631497590512857741147906176053256411001471065855509304410248843498624411101336478720705508675229579602150071606033690442709698701843466100796033437438529792326795046610060842416924894180430059086154094490692126894279318142507779963903975686560232656699190628508190818152830575862636665501316214681486184529519472078202948341773922921514316975741823565981917378982913242221380195307793002456362704281896149841765099966486912620834451682319455723586250388732814868740654039252285600598961562954843358320975657011859047819064346802834123499792104608203596941403045796723527064146633908541276447558607980927860465646706692371676023959674454278317794646773869567926634935912283940992654542401188184549343244010242130087983534584133489289994371827963263499555823978041179472678394894647563375703312917132389233457441820399574131978407725624261995307769210800234748108178809564795274940536908348216225233956515701213031521014970925682216536945777633602812385726146176515639503562611729144661136122830286639002206140123857307980475166004515687754919950586598703589156156222952079256094688747261033069547660025171224265720456423826326768348824091342924507970768350469660177071948168999647353237009306146071414800875139664266384051602196128)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3763488851832612033385630440002,20284291498607521620078488072297028,2228560480287986919146734951034,3763492480381408787072150280827,22717170333583424789534391629159037,257527913670236370182445694,3931929687973529689284308769408,696981374102832879579058226062518773750402,5517642519494754461840478008573883507754921158823789992582,696981374102783361978372254567058719939208,10225384981258663411031096485055040515461745436156066208408,7552712757988553242054139269704901299230664407067864013478,4708209471102550558317183157802375693465045580829874657974,17530454770452222522262677401504685756263602875,261208879300383400614846670472936856252,308311210656097713647491773,85080734054256347578266549795394034373,299841940706286437993847495,299841940490078471507974859,51629137972070318842196368308340050649349690710032249246358223,169496042477499485394918228136051088085,4169533181028651826599611374294,33751187470226217976700371194813145,17282643431280419404746526927559387,1045471728684926727660488857547639225326300,91720334842237601688814523602019853862524376062689,3644649027684030510063299107555,18499667235662476670417514005666532,307104350277216626987244262,21203890422931499627331124237013466800486859384738343733155862468224031492,90989450175544815836427452515784427391506383379207,2228553225847193157074455534390,296214868171627981108353859,3464748115232804167406685524341438322885024121081244853231887997377415,21203890419639887837323418050195302375965441972140626213949224665020046231,1047155863741514880615474335412918342265620890826727965309381226213306354728039834527684533247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14724642615857009563716277980335384529044670878279982103391313614492090845305041681606123665496505917054667051320176854216351847242997636791401930957045869354144584649889468038748018301326355194579297478460290483113949865247996067563067570498336043595370982000209948107426835870694146224067003224892751344871581466219654537608824356110650965732370301074215667907019238664592730844254292892312077240942801330206234626023034766444523000062826107743393121697744306370942163530456345133759692519505650066009127205136045108778991399771719367953694453875483873926234049258575036179096910547002150953470538292180770711418872581774956050823112481558049806916991347527877892736690400753686301360623364242264005487071247606583208415252713206114511219476556071729395905599472874359622688650234023339830804872174811134160067103130063948352846885168368984575973170245028503901183214879060739074533569947014740903303648700819292194744295009002833977865462845335058280795679482352817694188879035269361734942612974506556756754298236273249272361285530421495020174297548498919501597034555539005133539595751464151975246981779012978488413167653924221027453578269836065091360741412211295762270950424736929423976495235469614101351493857342424231609544656120009417172630212071867580563185701984680014290441897953389648112363700243759022350167027895376375107848544101746696785748070060013738992231042997228976366760960432470676073095135298035877759490889335538899424196563127844785821539906067483804037378869135344606009493576170686930209623557822449279422716465571252600662378297786658077100147613963288775083269478954937421617373914045875836219960409777571286605259203455863109462549370400832511931433923035285881771362925867182352687032689864214968905582614401345758226503028079567288260979043669995662634035014424676383119671920380443932882164981499524308158040278720391087343312056894114580265258143844639231239989320682620553574940472934130178007383876875423336966742673967413090070943564270802000326154651676105612482548978997220324972277768534666193987600305551933766552813887079860718662748143962491706465106536820446852198632282884826389600398773507447457460268622225540562492870011622218991854579333832327375706374414117012010835663971082294182853149187442150242622661179089152081121497981760863492853594123617962069570270762685619069087632129002161343210219667425893361750908786759605208658352175096760782506182412941337069650091227493333418724134450931302693836606516646885790793413028209991346977548484096099484414542382437676929684525053334110089692162600378540797566686649196997539013708941620161660072512769457713978223788209541601398714408405836521727760319487746458475389637736469635393221895907241558466017930118668184650786889918829377489078793677691969389077818630018078662678986590896675101958265195122945118683902668504389149788449297231662145314157476798203521149648787496)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24015492136224988880823779756383319,38571000750975352895584320938144846994200593439438426805443712,11329475542227578179902266043930393810800909442,51628770161163869014481984441599820889224799967649979415043328,28924628532460320874076282003789542431442215618486641137104400097080673168793379903734458681365917603896653260031302146661645,85080734143402544896157597950016789774,76335663271005192162443547290009120720482621829033449782942994,422942885160254414966413360092939589927496700121755443329323933120,11062215077567907698709691047612355793132625361,10385831793732464303987615941828050,1901694739825431200315106926035,3525793483219698919139366247893,206908081057706818336443145199182700049457470167250641191387943015348636229350180318748122,11062215091528046849893831918062578342999006683,15603897606244774690081916441483736363510906896779676946394120174002853292788174200319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1078240337307649865948526848027107963064019374357636247589336984450376991610696234656882288152069028501841445132521167417295052784175728589608746359873810906804648117386556759355721275516933008894944387644962194593864759562584431907384224496038935307938018438930662504252012752685679347714460606299238036367269711178375638238999600526782683233824581212464755057313058625357558448269600414777449423946231582173524712895883002384639307320346825613316395922656237035291534068151710113027992769877992043119684317568362407631145888937485673821694475209111545511794658718802259565523515890635665847673827840978265359622131329796366693485845454568558734063824385040877545840160380754024517998665283361665910361802022562940741562729633174307748045190217536429967575785651602276066968984344522033844033530004586143509318891953719626662658056635096300549651065581441932402690067070654348701619800934065898674131955455265883815089700302639259701348743654974398368876561711585471028852882377161286118030000848671605509950645440340331601977193655232578335740801418567645747441158906563592505354937557368340517117181832219025349322819328777386704075563811967981536463305024914193031040163356892758342085027506759881661122110668666197295028994254467664414937311093920066167254509115378471322796652077869307144163237904130191787631363038918911084137379087976663465686164131715618652530560552717282314021042107582943067831494990928649218706705149815553457307485286285844973650580176371278362079972460140301529058456567650606760523218544427232915716805328926844089357486546402478642914193881069705889817634319065161557433075038648493742408639342429634519274836045055029836972246819116681201987664408557522550824460340784335170571332161724507797364371821736501860442543144167113504020596434453782013254907851657695493161651225237173966291005049574146886943624361977513530096130824624730027040995197701174346313107688725863748972089166088438008481107674562309624488255442475500289124128828957398428918430601453076948288201744537904067043314980064318830236781994826999892923642912057970930696363404379513117466233042152151338075334107830221071538054864149932003699091489726678066818406178900264862262535642117352334701847133469967836280884962503031209073688562598617571386987492451025837826283983552598602793351049110201395884412215062000262204561114487159746821998563483876323929185990400129288019801311479166705885180658409030784464050594248536919147670971360135277467379457711308304066339528989660597522701230117610033854413238763207144345488822586025980559358994982956233872513307514383257651992557553272203133621522764288570709623736998039138043068328551959559232457962060876039357889053372534094406094005509753178260966540993363198899898382935092339271815494936978327603965195437390927069006810304)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36749301304219057397430,31436548934595548847814,279288873571240062810693321,4107749086650343115,4107678717906165454,2436498138227898598116036320976,301050128710209930880229073,8564145012689565923378682229689880355033718482,302259054529800367040470739,297423793973223808626892500,265995560126486714467393237,72450228210301701258760147431847206615,1350403942564537838235371818387781276344024,769327164419181450036188919917704864691482467731676911,2109697680940103650995024862961,31436512846421143690994,769333375801210891088248167723393689488494133083283188,769333376514943627798642808560844954087619867102322421,769333375979725743033907853163987715544059190958792438,769333376247334685416275330862416334815839529030557431,33207976850400554950393,6302295204020796213903881990704713200060804361753002417914,769333375801281669820567722923794071406839940871266044,37339525052583531093757,34831578539479455080192,308310325320560923475386113,499298908349729660140625666,372358007833314454061358851,19148862829528684590510480895778565,20528254824074199179693125720121094,285340291827831633759870727,1257898213499882300444222693128,6302343096698700728927060066354838896297216976834469469961,162184477422205975481192584299027635978,169496042942969776017127668005491187467,3525799527848742913905338261260,3723877190198438989235613900557,1267801728500530172937626361614,1881891329073755308344841182991,256321348637542010306764560,10142413177600879592782470374498065,10385831804610435641393031767039762,10385831759876785952599403114962707,10385831787685473950608843332296468,1045404594313766638322160378827955897507606,10385831803404314033122381105372951,1045415228786829446086997191256831389114136,22798626846204369433636498041347865,85080409446521439331226377345578442522,85080734143377149040987331453011140379,71786750255154611560057517348058439452,70157788263299990480607509934066420204546237341469,33797804233626825137951,2466261898843615327814699458337,422945496164836168545964979123399776663576607908257201484041461539,1350402613336522241440953136410599131750180,27585344862694772468870785960681254,70157788263299324487405764427816379472603009720105,295005499630151183516180268,20203181659978512685097425271856942,20203181659978512703111823781338929,85080734004689179900673186410368114484,138255290195436807285718679527356374838,308311063262366074879844152,3464761277058913741612012317307490761181678425610611595216727552466752,2545513032424336043826134097729,3783299521305032704646066970446,37192960029470453768016,232140322929415510848020309,28383405301005361039034842159632774804351481553846779354507097534609924017,2466273990020326973540907392946,422945697032013875591829253799143811680229603572140955248913981364,3464771154707013730677933784134141093514590358214328855391424079634383,625341753246244557273477414324663949686396387465202357698414157782,244593529778945089924608160809835012055,62535176240639861738032375217070524467763357413497656713387832803437905565730965051303218152409424126236998967286,6238873996738743239678965129878431290925089835745117339128893977339002698226730757444540576846165161248235519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 139682824632092230317020749352600802910614448619947016098127215927707598476625827792936676015566188317010353961349963924595875837090959873284633496961312548740058099605258955284902153151611174386450557204987869591293056464608262303261985211569716116771378030792303630387980397983419917287936228271522850462845716081827483968180406714576037316595295700755302460119945255338687377955521981722240113312928117748491589855633021826127861176332980496763282006350124893899906033654936631944369523514678276758594157838754697494856334999485250461951532010462699644675156890961800596446096944194310135703050918446349508218809973122698903728157738381128016804292176176280723079487775298227239120503710812011888729229154856441886394673215381725845469764543851256519436835845387453944098970656110878029415591477766062692630531590770279559761142144806568437556971828696692126975679794935678930436037159763068789160499865379141098120944188486295418264693791325203276148285123793789395683001434268742347049436761032066159236869144861051406369108334014811467420285733391751162142934742497698571517694101646064304049732368709519304284829824513877389820869203186108000587754359163434013238145317740089467774512201552116044613157920296174256394997835759262805534673119961638057448021897397814125491625719127198972582279406069729472611474775372357713683338844036376932656460147275154850695936123404515656622212034118735843060609453105979537793896112069708912281133596329896477831640965538985493887944210168249342955014204441548595881337530105550197422437826691811449397737463070677845744800500804889071593270484749245311220117794576439636394760726024399056257845069111085576918861088678101451617006924069429658434417225240858230624703064809662765020307969350929296406099259666352690079545962918544233562033120754157318540343473830824063254191414731322188581770176746885167095489676472725274078673791998141822764041241989850573462151790896495767819009148302185717660059966226697112752496671562839410121810259379655218822838657595969760611312539191608538323259868281622999998547602010681164891633027744386837762154512733801946209528887419231567042414987739433122399270994542723496577457129679639917423273584440181457088215012546353059183747297275568894525520295856779631776461480443083878290376267775649675159229983155334511373837464811011666528911718097690985323259592083686551985570646169398682488393806078992189979467189224957686093944608628292803710542042901202769739026056200280909794884840942572305001791016587692478575078129911163704446457648771390952700158310769706775478133807046949738676769808562268775779643938106291276726953883161831476223676867117314531779287709718545365027594683829011670602773465853700756037057464728182214633288711027013075121529217412074530893659758354496419493482461467354815297487721360847514075910125653815275056616659183400228129138651600822674876204429935463125874464602289567453843732125599801553305612133423000926861238648984789098362214614549710889160518115728516593349745551400491352588102634307738683779220641916479167908762410520781020439935208845737761031254825627752760442561956821900587250887867956426297027209685386200)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3525783811222792113367361429564,2476177510334555939558418129100,18499419642818473251706704196444484,19797979183146072394007623774642539,2377097571032865172355310166467,6302295194155258710388442100751933061820304008003653116361,155536227854777360888154419647360278988,696982703330828668123036808334367241249238,3464762925577289080390194681431177500745842377122252731754453780046314,6302382007718293005101636292603511506381631152542670823931,6302295194155392531193186896695828522371921054897563148796,408134549078168570403163408216466671359878013930417030733100753407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 86006521503028178785965623647624153830655500040886734266278991285884935348722456369222814286249189974378877722889658616966392433637899597275373541669985774941451420289156701532512456143341536896051751978946442731600314691905445392013865622378510526167296133574126528327495055414107617259936986828130660349072358361199618462831297731460463759994704336008387440396769407395679451917603368176928314989379143137633410046619698442593353687109574252431379553470147714083817204115871293238095313030219976760000136643034585918711852904317758705914849792216983740824366840539172515953082864042546333416742288610466132967038785181742162688416107963987029636844669117409871200332501217864420452042976756675897307498845706474067421798335241388198921355233696859450953360317779854907617045991918388707863443918394953561078672511705447879861447431588797802108948683553637996216817999618885772896678687174662398000097363552885270098541468689922505524583625214602440978859128478087862574063380059776591664500889258509269351829222387578371820217013235750884688039405145221778426513102779819152338929288125700865418632825690724418908954602435743332462519751209847688780412327838805486585542557494404769057267535730744033647474761874849028718161754895343870930687826470754216090827701744672189457132323258783901274770937432069228793947153741328391623711433050328804884295651981374340771089700697251073222596586234211790130323774901454003281399685182392990697421062422298110531333833301064025776294097544485533119378572622905919930887741655391936404447547730848198698962053138198332721761228470309150968766553758117615002314467327930440548792673270412902322764339466579498198948262963442621859134219137659213301779339255482633801796993311405021327988823638629977704687732739701561028621991492991194816962336126202759112427346167485688206453923677789892975249617416085793068268266533366883543934725893999271411963158168765800099255078342535698808279955120907594675728298031420161785843508581042830407857408497269234028373159062765412251972492435679677963084176173091058574748750746773045038503513050579341826606192211001356326057315167162431967300229612517498240383409334699588617158714125392276460284965262721783089199339596622195051451527173201586337596307551013764455009958458356419252790635831791690806778046723622061937293408880955852650120715322884864882740996516812729634701141361253265230790764564057916513394483513954852454521434232396027651760645873518030465701733865606032162224119722990265894231606126362058267507094424392198370318724259544594901341781989863628555406254589067012719123733676062246758639752360975870010218320791484533049502200896187258819584539372573099108733026886353376561008725890172783709896023079205212522634002555289029702775789923634970567147597670785496908452906222584680620705016695633885489248578757675446538172023685035129344360957)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856974723800044570508589658513960,3109852884902137712962876285581,93911516579318920854829150519085743710750437712569,3723878398533872721526152503995,276871759909884330202276540,3367348036162021218834153349821,3367308141019678094922330579647,307095494705145344212083392,81756933848534357692519516704634184388,301050276302181319259103943,3783299521305122776650426032841,299841939787457569163846346,265995560126475720693293772,2139403409131369572242070610637,301058836564314606005330638,11374741344233143026665970424520516869722546897,276877220794718876200477394,297423793991242609478181587,165508845267977643415492144741516059354,20852842767664494929361619251602284,3464772800211571051883976295953367758020043892460059119796731872453631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19571951882177859750378253851464463865687998445146047542471772040464637810591790286615627232650542125596370486662112683417573678356264295836161926811617701616435725876358239614821829671639133573647134105919939034329386216666895899535768754818421014313019907068046925124691880575576212296325408551725509601253378008683124028439394032046738618910832401776080359189966422661577602458432388585954785140421869389192480246837974711222130156041994222482806581961098883624016701680372248511576710341056749556002933496790566658284417223831828915244229864445379624626075060955513106111770255367960828613855344963372987664833235331849169279175568300522764583096932861608233375719227147345720477214827040944157428377942692477932644835118864097928574087244904402152500462323512114099417870650777132114854760545154340558245016713875871785806295293099731671491922701006551788656248237918795235879172607542731076573984160859565981113336159655786250863364770918473383023026901164995662041920959134810381820739156604344054120216049688738224042067484714886850288325985175702846057704439060086634072840769301548882603487825642705653440018131517844743206286725339164161051221228635507323177155502595067470838904646030906910105122401016188148094139964225036096125219756867034895329694866190712374744244409800454261340761510168420068868462845506689765432798857980175925382696686429661714225637577958417628958308086760684536895041718723979418367255754967841598230759260627593520731247664426631798034643506675768814396225031985108610522282938100701941098684864624398742322859474201462582053700367102660806525174016929012775174902788819433244175988955544832484626703265427440274226255111073867441749172402932297892789920336731686628556078017348144104991348791579557635584558462879615418752167812990416994319388142984917635133895239711169675503619740727670864541495298571834630764722883868383673219172816026068186243216401725942176160740175167368532106097473308903586975675549120974443871476952653933292153546704034132514385555769293037285318469449256667868433407178525604890759792763979721207738719643235533704101589389344026620467308752228565689419512115040719086682567633356151434776996009502602336531546137685185436373810854630097752697742189621925933352713080796448484443122917987301189025775619198153024616856477453677180952688554825124919208167306413250827516520915207095611648701335940251413592812159439048029200775362902925372624156076842097528190313119466802452524185565378484202102734410136832063283671824878023822034241259521317148887841601256096005057581765122808048218758833880122400158148469541680848948819516179773708771511251865971816623173802414362899245646373770809787998480322738258541340202170587627063889800878370247491546411912590023641903745169887705724205109430293249924499981895125179191230648646945229371250799243730324447812816473017830681854328844792171365908191033727114122447426206318776)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2545513031538676159904008872967,379619974628471217819821067,769334106551958771825699493863499652847219202375721997,32026880723170248696847,31140950614475461436432,34535710009978527065105,20284846164661863190820631143326738,279289906697023172663288859,3723878399419406447471489754140,3109856503562993133414639051806,664311603554048732349734839238906694378541,1017791214406333026447228085247235521181757004785001545,2337507670653596796545680417871,1388518230497209830032462206716756895016016,93912765622525115116443823685531333951509006034010,3109858921119466405711731139675,37634745028553745441884,11463808176186391656383279190686006628083213406,2525629821499131894841713501279,277154422952923298767151708064971564130,93912765660636740211588931593429289983867045717091,20689959498930699890232769186767972,286549217377184074394117221,276872350151616285113721958,232141652212138812049335399,232140471224095774313161832,19067366733056565541563028217406569,15578752650219602876309153001120874,19148496369051549282183754154386539,232140471224161745010828396,284125905177403645358384237,286543756528389333416551534,286550103253245176680162415,305886569966517757754614896,93912765600733751353545912865146321005273037055090,305886569966530951894148211,232141652031972836721960052,286543756852661700726760565,232141651923820474967401590,232141651923873251525534839,232141356848038860350170232,232141356775963674126197881,284125904889155677020628093,20203548103530391551091116135031935,470300479181984243061499011,489643292295818309856797828,494478995574276826555622533,2357321966164867800048237683849,2268138292737368874524654052491,127620167996461131911213189365128111244,2268138293327772738289067762829,20527700224519338075987461862204558,18580588900150483408262286074586255,19878663114784633073274879135327376,2505822780427843926286019208337,2505822780870601839240346477714,127614487970904789302870812965138998420,4050771934844069234673156007061,20528254824074199089392432874661016,3931929687973421565516031108249,20203181667233543648580061000770714,479971885738956260898907291,19797533475160657814053705651463325,18580796878912639056599420568478879,295009336624980509334480035,15577900838654786720336648629003432,127614488228432588200351466005399151785,493270070439323704448001194,473927257325489637652702379,478762960676014545556219053,127616029998616332367294552665055306926,4040868420433627166531104285871,18778272889674375294321554681001848232334664880,3892315615719255397562290447537,15577940457572337426774320805455026,15577940472081513693895267054527667,15577900837447484358381668963329205,127612865457386420790940138070851331254,127614163670250338012240014369685284023,127616192158830149749253019072460203197,127615705321573701272928588130626446527,15879176011871552341766974770895520158800487617,4708209471833479859177442830055421983101210354337576527043,85080896432399606900838214405924562121,301057655846588688633406667,10884026937243816481697589070641883358520157394,2436492093451136588376252818643,310730685608816438249792724,2466208698727485278857039586519,19797533476369583633666135802914009,36749301304219056383199,31879811257309774587104,37634672962161467303137,276876482852898336198141155,301058836402119036642305252,2258229936867147071064471413990,10385831787681637027841506108286186,34156647478486546852598143961933035,20203181670861059013253103628592365,3050430551729400572706068669678,1388504933835696859775657761666870529107187,93912765709637401048204070332155233454041668166900,8564183137609780791461230123354799455544845569,93911516579318920449062060584757044507976154391813,281713514368987754022610182,18199477126408141216507542238104314765246375177,152877447344653870125252154419914482964,13203641920893782702312004390577990345501222171,3783299521305122719464814519582,146232605647931150431813162214331786528,280504588423245939216590114,33945864616762796942629,36454369591613561251111,34536232493511633544490,51629088887299602666654555981054566775659573619256021866161454,232140471224124361615484209,305893211515041631793325364,93912765600742391335518514818320195751164859295031,7699832328814838568148893549355550288653490597323114095929,2268138293327826854052363642174,574732601542172836363573206123508304773011748571194699,769323143817780604960240380792600898757079319813465424,406213244093423620266141012,301056917940763960295826774,1238070616261937829774353147223,19797533475160657814014123232863576,1274166737589682273321733859292215231522138,304685908342177009932182876,32470161148235592410462,17282702857238893879192756805838179,127614488327484718075958299018947339621,297423793991242603572077926,301056475146855194298426727,6866253562329629153639882986821892024511872683933952517484,2525680601992122576218187900270,85080734143406167983456963770077586799,257529536695482281176868209,15416493386689754228425211498800498,3050424504739119251528302044532,1125538957013644744832531775038627776122556255750989182,127614001193071883220737512222996342143,696981371668339543485387276937086462895490,141578360254232202386764744876591818115,249917580774117165003100735619352634759,168165922333020803450406572100442662283,275667556979220712499291532,2466208699613433593268043916685,19797533475160510240076926719239568,19797533475160657814029516395652498,20852813060728853204875530807027091,23042055352555132662802367977923988,83083646369913287366921568327295608216,310727143239333998057498012,162184477570773288781391506868415767967,2069001871613310600236152527481607106995618,301056770294751575146145190,2268138293475400806665931466158,2268172147087842946219788740017,304677643984516255467873715,1350381345688569809249090585069086472709558,3763492480381408793662777599416,257529537037775644066325945,18499786111760451003080585175999932,1267801728500530117955602392509,162184396312374598846583753886278886847,5983569059884401792606521087014654862426161169232282658246,10170364968629239795146898594766632990549616074,85080896432389933723465926091082081740,20284846146524433545214508183233997,10884048715315299421755620849402289780759602639,152370109874884239084774085699173937800769054877138,19797969284462789176591503024596435,1355837829613123006331803457340462128440789,132938378350958520846643255107402081752,165507466361258010414559547928082392542,70157788274191020145398969271999846500723602662879,1101551327785555570753416836710093152342533398788711904,2317695794469326177630551025121,17708838953968984527710759524620870498137187810,1901694739825431200318865024483,2525699944805182400079638373860,236630168525242201011784164345737684455,2367224277700905151633784055272,288961608167623002966468073,20203696699860567391509100359099882,169495961347861070788236532334697915883,37192905966481296631276,169492148215240293648505106488249820653,2070082395627884945352733763054,763345968968404734495819355586603571118095470071653871,308308849310788272138167792,3060299011276903786747347772913,11151712112845908795969853706225105007651333619,19148862829529275228655988227712500,295011108070923909943043573,166173459632335415518696378212869481975,168166571459259801213874041765312341496,4799387233753317582904988334612264564833928386161147047506119425074685,36750094003724708783614,7699832327718578519345971564758891203564733349875408840191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1205187216496621785595175764350792138167772295351626928097600526876088706883036268987868977446422747750968243342075957354503649919109064777794186328282756144609545843179937076713569627598405269575065218258031841228676036392177076204785704197621071261307251771217955479782373519360970058507621015484852337180006323480046385420036904196169904140361637390170296755045036252013476626886876030631069933935348027116642479381426190056550090083739217618946703236546919330163688629199996457014867028421525655487054301509746953953286215713898156900781838435228165145664733846254052602661388990390241278639832451986989297301017153501040810692423638112135032572886057520693824207933324632427492175845886262870708043625150429434016878222175125466213322093699761539485411640511990973252786761181816121252241439550725689662358628501243911532672787751021000805324513753708462119107175556387566225932361386776856980187588351957282283840096200052312686818055061557426862694463129124270252119662996425621185667795406763867763896337030874572432925940543990274501115145545817623133091563701355348008450342901565173594680127036293782691050377116434835131213168475813523222791474027353431615969112232325193935789101017227427159888745567468167766015214036186380658317639530187995026615741853023128784844374972012548621458286069835569240501345549836725138559589117470465835668074340036885468218656239728173233208627523999795963629744919872532947556961925198574776127299709347277170191246390765764839131555982896716010623386493220104942391733791197134584160685394624169555825091588114680165250133428856184614762949953450579194057872535033905444986868378543529147860290804879848650593048586966666806949541533874196288554668276009379473235012878828108054855662384041215153658332912334336921630543851356114031866357374528478226931805217581815011823027622868073556258904957526674733351891014733153936651576074345486876181704464662195653309449929039032555581940763748592791515908167615190703152460181419788824214404953323286917426391584776487273387344647683486695804355794486705531889732087818269313984163740821290596422698423439537935673644387419825261685129680182697579653234962940052301098132972578068540042727536933825779631529800106850237120614324013465627817566621556542235019990746936578285178117107053446507778929879598632742835431418786842827401990637066739804277007045560542091452247621316378236020860354346212196461914430908331451027619287077399592096625704457097891290920324951530937416451307210386739460975207264879779536402417513829766685829588880378559834298364342525645408560282882454789272842410943268233979044984533776822982204611436476340563152454473523539684781361224263949415966999831747593663732718537323198105197397839517469990542346819544474577767121611289802534338458535291219403061301758620443768774792869425320302614822519326657258931399723756959869508134808270495874715611760984487443694937128789436224894321364369747350046665776479572450014142191342326851811637488963938434600061103916781839273610588401308318381292107111632953001735900749549585488625222794753387985988828712179975312033018297930306090075878925921088781401579442962418110961479713617508091640738582557920860548056552323926107062349188741969353335722287925227833063531403995769392883065623492986354108619105448873327031283189217314626759864199508038510022225524931729577763471115368199055389697919674052979941181342354339761469708471731960601003660096161123401992762366066269947314894091344380571111467324252162173032971055057447155362451233491217714443209195982697726509811441863669904959946291372957155365853031627581091997501751448351480971232432585014664779385146771822572321812535024171885795278052738053827766683741537279723688148763712975472255601922975513766677794995635471467627493360145475455966597965758592366172660651810277122588708774574022585331436947525977740821723590352955074465254019432748)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [939920938442209291912350044526231836372641509143619073,22717140643576434645281518821975561,499305107032317927720134157,1355837161997308678239088634889386070124046,422939871072418847295009992979791985314093444514289335042793448998,93912587194763522396401625854137563725989734688450,33832327020620519869034866661992132,2505894113692605580498150893258,232140471170096582067496651,10884010601031585976279825414829134669454255822,3050435385071369669202605418191,163511271310933197108482555917449045712,81092725043218839398160949336588723922,232516966667292003647527696439261363541074046836851681382574821517093820606167,165507547560195679483844701325791078104,1241477690801010660365193401130675263022809,93181702598866749639148123367564626951531888781018,422940474483429900269011342783220927008553648564154718176687335139,1904778988177380046792156681377252084542884430734896194788159246672503587927402302,17850659869129711178021373298779983,769334106552062223647256297247164101149522558748370831,1154365404869250423395879088706357092591505,51629137942134745600337444058055889618179035528749747880765431,51629137966079987534315371457197196194312229641982453260134399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 66001323026395012982616241257884684665885386944909162082220873135282079266684084184957872367503185581736915206219566780966858832110946616146113144242942755229440740503181872489214381911813284299508876961446503206653196324686533268423048745115934388453023395094746029033286965064689027047274620537271235861566034034280133981635174724404408282870475369939943436162561911897492845267272890768719332559052681834724565212442990844404735255831125319904254481654601246552806112839304258866224294634361588084076262849386599258234601789399465954459293360160499731159791465124769885685758238276039163216468382599060183235920858456866743559314969168200609286570974636345980383480172377622999228553731920511850396490145394556362459323572430500947954911042371068382244115392200875148462246194933134710928131095187641381363176658213330737417263821512089782423345254318052115796502698909048160838582507541927625188519869906417301230326981184692294726088041977466105544274968731359267690338274197675254367889465446107303255535071785901976565561682107297610005810322861720208812115598206005767140374367290817555726856535282189382428280506900204931474063160316454643618410829765568140246150944192114842631442493055219371355847903886955157320773498349476151873597022475320633240758851545741118280068931987865522427517083465785081742458321555701519796180118037690464233602984952158564551954627936009006364509614658950303132169009219603945213386192863302464731333342323717810323516378251281197757443038868125104537801371407455798489887054618672730201534940387517597969772289297589093887896620201944625504798300986541805520776226825657171407880390484730827636224120478381965345050223583843692684696406738111487398747043222058741768002033505562017292592012997491330603889569124018908888678520496365846454654550298413245392195657103980134356750663594763882304032661800008737828863161271312857925290281549262029563563228811795017832573913004263704726252593537756909446648267417801678434183191202914109558333613205064691015375643019539237608557643715089130405983226337033049416290635341292277557978227734624455202904165953297988330573139059106843662632065116037632211031385993542140554216314906854316198410367990467577519304502619732096977730342909753084954269579363613260864405585597244795950195304019565070175300422485758880214433424015291022636966252665083328892158097491806693425622409221484915900935954834712855060465845022454783881131516449675301790402336769947187175987501243141358708443537801551874600890284158954948722395862766899031331171403073197304597660984420051648536620385267062055503010439693696208694816976837558629998909922134031183316957680434617089861522758004816066904306881003480169624011324748565438641265165040118865493399129769087153475270081404797893641244992022859544939867635474540138046731498312336639571623239837854915964316673395212824483631724)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9456561423273702812707243000137122053524203571,2545476760959966394061314205857,1372170050995297886870301808219343631853934,18662085013552287127045514213730780,93911516579321580122117100865693690861183233337821,93911516579318920449062076301382328762575140858334,1938474340153106203218856338256224802449888,2545505776507424259959041305058,20203548139802003224431331486214627,165507466064124594363943468190943685092,15577940469663661874506628298222053,1377626535569432921160978983993820818975210,310731275904626796955445739,6302295194155258715834289199452980518875222179815472671212,20527700217264897714546765360146928,2505822780280269951706110241266,145062601688231053965189942164688999711751178988025,3464723423825255235956127208683709822553894311981543811508178651097599]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 21344157875780394828349255394953650605006627929976387112055501847888197872155829037438790930566338506248804787107330350411511997089075687101316628444014282144157406690426310201122393054184718727263586075160068231395469662683823195815050972578018809308510010687405372175072561828509999404273430123993015963202439574394364090848759956465970429205713224138299145084640135824084217271880466620938196259610317238432736961739985858000602927836084241382290313042262394133928861231035061304597841613061490065950454031299517746844448254541553672808627444328734378342540871554499145231394496052206609662978750335563746660772709961107672089412501755135996292360023745909904820328416011856315581611182044634546030758646840299409004938891417343200041329657778446171512498574951288040777684599650964421127133340624394985075036923128071917283265618534165614902467954361086592299535614251370745510444124470988376179754073502103423387645984532461610600348112243873719667896018436079351699072754305435526663560158402795885504676254589452151278097020054456634499917365174766818627918807674684183588636846062568083950872898410619606981475391793986279046340100351362120266529196525123176455816234584688894488640447961272902648410508522254449789373070054448407455792328924975334143652337363707493148067299776948414030748017684838860439086993170831228107139085394426724588070685039650520768956838434329844339116849532530979962824590185234154405154539488605071356188008263080318690107766308544265474136101229930284196333557202718317892167511809842349842534133264900833330028480082125720632539976705756105677915046630987494154628747975699627414179812830603351525276143420043666826752567825284924421714678648277067014095332422125147196726554052588148570982071604483564735435967212304037857201375421473193670498249552613778064041418471667280934015357432724093095618037964797205917540527511188625495570520483163236682619151469315986826678509225375609902561279529475556770145472214179161020502671363163093737846585971676329390715283706207573040087950653776522988381899865592832839350492252062975156185182123051540953551884289814440774835951708109286693361985612710253398489734133524936709668037652267934331993768215356244928167283315482758288131279824619284874016744136276315058078993954443662922508345940811546357295260451228876214690578164204563572405314640275383983138956303518864971969207139361853285848109368483404561018548879894912349246123587270633725936449323116745499861238633865281814800387477348461667733661182232974069002188964502380673511221176215020270880654058742728730414636331122048532972805113533313885746058063436717929481351965084308848275596035720835455248301363179264622877018809937024713163499312410749010021208420423152760546238288570266321976356170685703034862694418395813330672111991944312798593442772130936657065447454020949660646)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51628402230519879400114497121919133316015091022973063614343688,1904769037294360720812987719112353774741542447612124244091963311027653377096854050,33650320221073265666595,93911516579318920449062069047827411061605953088041,1361283676712061783007394327969698007755311,1938375978011664104218568106518141158894132,1901701996184650253465426471477,769323143817796939842512555311411021133103355969579575,422939871072439806691373901143232698689925966212099166982753921592,2505822780280269951706110241344,2228535091959916952034807556673,31436639010990706174533,10385831804610435425213651778185798,28885518618802798897955009057827399,34156845569445014745286324091759176,1328614575321238522494210215934316895021641,1361292981308161048572098779606948107004490,85080733846228018282989938826931907148,18599866928086454966403086633127879384866138701,236630168445999530354504638092465023566,1611772695421317111137172450790784971352655,37045295905904797952592,36454225456618975275601,232141947287973219868355155,310730685608816438249794132,34092880057020468800085,127616273427155327669698433426777746007,1257898212319074416781253978713,154209028426805252017822859479105677915,16771837428415488374680527273848826177115531869,769323143817780596318716538964444351596136346661333598,769323143817780596318716400255922438826418544684477023,93911516579318920449062060578115459992718825859680,769323143817780596318716538964448926893107168290974305,7700026920454043404988654180942117782852069441797180271202,93911516579318920449062060578115189752551927491171,93911516579318920449062060578115189752551927753316,769323143817780596318716400293399286880475631718214245,769323143817780596318716538964448926821049574253046374,769323143817780596318716400293403271809585101700770407,93911516579318920449062060582100046784632636418664,769323143817780596318716400283727879981252040217832041,76737593908560940915773732835258979345504415406265270436538986,769323143817796939842512555277556227360750553768307308,422939871072418847295009992978461783485323596823866121558288149101,628634369298931227982018419386441558887532875287773154578871003758,28383014287976490574157589112392302546760797989356077939720584380830820975,82964478830064528233498835941863623846963121284179365546535536,516740059401089217115480514970546746165619772225965839601201949297,3464723423825255197040721862490455944342367903345825951530136349092466,63078620532359523573667055049628791769807742261627736623590003,628634369298931227982018419386441558887526826821752347086759570036,51628402230519878820191649533503635679360790573837158401747574,3464723423825255197040721728626087080157606577108480842450961955433079,3464723423825255197040721594848838474757610928925615554267494877014648,51628500409019583227340342381743236179500141034348921668676234,8564509838593468514565907369591311844367673997,1285058432355328686190332349889365841160848,127612054081768068171110572416739453585,460790293276024790528223875157314373087224116453096371021440395926,6302295201828543752463010391701274225205658978016300018435,10323464717799236672552021392432915219130821294913808411420,5149772753296844619628694891613729250406669314364226390374010950757206,422939871072424839086883010680960620483969335398721347879384820598,769323143817780600307374369182256364696157160439982968,51629064367370948589392693184625162758726160337492929780951938,6302295194155258645042925887315629609559914732435945728899,6302295194155258645042925887315629609559896718037436246916,163512325996232586847734619769566276486,163514841440921965260697907628930509703,152214861855144632315927548767875640203,51628868243871640721275687621327233763199553297968228123716539,322081425153287600224512036133898384633396470077563025751482874162390829181890,93911516579318921503866254202815914356630793137093,1047161832348941567299061754327685542868030137250176622880231133200085959083007692533593451519]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3614282313616711459795350116289041386319854126269218120988764407976581979148995628675556588110376200966797091369657873648390178035767445479284464900031351690071614489103383054973331449873898697049993273581819371452877762421952442332329798528810273259139554584195390662348579670325498516623871293227772230176908454254450858692429555276438999272398302662554958101572145451819830701609249007068034568056520910766296800714911884518955053807144743245546348762358659397957520976382224983966608608786679083137536226010335961039000914922000694121957604067435961702841550839497252352639818727115390382231986299479679324073417076361110308936806999592738472836182572010041482419769879607549832798534252134548075118821433793182906466789880595421620031385782261298429703861683890726457409874239930862888158376509006870818798529273677357297885836029137762599080142733584600204988308180540105401071854007680121615228578461225877983237305216328924124014059545001285971010609163915379602278986976588133265934016628035560603407893171790539344480429836757331862514439009837789160941379763276618096868125955579180173516000111422919041587204396476973748064394539348183431565109299713725880571810059515389760589044613564753903521228395987562685649815919295137394664430262490268898708444427962203235932244895970001205740860139254019834747947203238027460706639077313415160922336016091365646708738550535687211060622213580951629590320702548306959373429890813330929681531778967632498750877546975432603269742037452601095510370879476178230002972513377544434368659636504048748442991507135874279379946048965210542180840474258193617186272342648886106805879512671719867155286570564900261835582669788729357938128514910947661338843327048090270841072267442979338561587085756534297062093731757781079187970129338302544744927812762688296398975865202625011220188430147635780896893110184211536141015583971073703784170271631368301467059697826646939967049365906269450077365541095404459187163319038807792660131185266241459436351896243895939581556352447485134548037543630409727802042947140372461718657438404403800644928809100582701533686814403645131055187403589202753101521688403391085335167842718286763924162377194018940359973103040321560924042149773949011912271370055825302064983422951660254595517801729496920248254945307120124031616627373369569970744171605331924966642101431182256255659312570305800678259129600561087839397012449580059306890474454714904901048936702387824821242523857767868595320706833985542932584573740449851862608093326863569265453822070672975755012610971038355959535896459273215375181812187141729535554716260439431716885025568660629530171656266489757050511370954600288600661866416263002686088396016513674804046459484621187601432585633105364246834563970896636838767729434559380728128890137977769761000933348469738330384428384335587921550826781664572422801570346029202231829340493403836501141755754003624109944626378454714227627782278849175889606331042831828392708503892265869516852371326538838620217876462379759595933220112795851186151839971742528462013887215600968605249407275766285075102502138019551177434041096464281064450275564957199589352835574644264250903485)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [63078620532359523573737841760318177781403354832835303355362459,93912364187311537090170210496954837242374674886033,769323143817780604959834732600528012922552964464160200,769323143817780604959672354429465756800230615900138994,3712422594269893666784115664467960165393089145463812041712016314737565767398424433595068370262340550699131513151429357050,211377979201279804164600932356590532249279986785494761585125490786111041252385716588588543]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9141219153977861118141091017996536184717178206030585408032538645549588340703421150942456934398972077317834170033230308906196938691094473668531939984206446631807202693047330935205992023420959321658874078573690252899523773902197518715220807422012633202631051845009469237830123718839835859210413707082125087852853413927923843528447532297909420725567048297590312287950532849525214064922350279176770517925153112979196084196489527934225882908155991741853902528757477736319358298365240386271422755602280871903206641559479435151971359029046260514094289972693234669672533172462000837290516935987772638524202390073409798792832473698432358941504591801453170622999043311201774749757472048036759558776463174116657572622659653509641831700348296691840383799268218757107516486092836756770955306765336527415721138144977080850808947598216811063231640419891178597588293977787500058354274381226218869366358566928279416193533647594796724189555648204100043842106706403209013869682795178440542004616345540689921369328560565833003785465040972549718663361570701938610349899131467856454100947640396981567378008681515945986841083322682121162988251536884714092692873466720828051530761298776112622806183122622032052996100311937605881671230388175992494391622897880015171269797929180292848034558618153574784275853685548976339876379426061763174936793932523425306320803192104739939353070426434964385744149218253211453291417222122538911393352394288108299669360129108085354168108122831398564264070043527443011456598483067414790853034136982569630902195228776123504985240613153111298596528200375249917707353577019670299935213487461333815810546433981225376872130612578191418852182327311951029560442964040138877727142978281389759358780348313152779133017204642582855606884823276240499431451541150766957458835555249855600669012589617431476306972933014588733261469551600175743449962637215059053704896922348203783102641467808445868544678841495716462886591022975806015627268341574572539654545674293631122521094564058685071524375950997898538938436740708420014823901689357876072070367129668140287120967318026921394505828078493348041003551806392480798538916905180146392107121832871951726483418682493341289112461686134725857998889649896473758472902534967943462613545095518803586590323895011157289781742409243708082986615652693128751522199210368991989314431671838338489036643159016326751855354946484021703466933343272353502929990946324169153949459264043214755567527224411673781731862581546481917223849869263988700907288566582920894033614443020619130143317896579387595488524604634417880830220878169190216225096215570749872082662393407224647011097475282355262474525942307641537893986754813375418164200702878033663819517177518374927783414992504621943688681157843677419573472608037709135633403441607579751707374100087160341163996307584623951645790194057189305872)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11463808176186391785139923608742086880164490910,11463808176186635193862208057353258645565910971,6302376021408701583990517811706369460827435149255922069503]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 463253059215701203728028947222778146830073687490869077739127489873230029960731623212388177862168395151016044127322500621054831607192045372708792708416292141876606892742347769097996038910880647632872203252509798203736390057696341279412954303938365856996741389116650329593702810329567112061263694539350160692672474060164119345563575333771800166204163477021099565585714991062201392187372279726891260934993873862939212840550904437589043334912994260099419095527846812482010445829417546167049403219498234798998265727533935240581213875761987160013123102122500570738039991181837128432004794400790205470056225847685335471417376261398585860248102900204597170660224567502911264535433982096824691719232528351728718046852753917283852854614717061537462873770176137489335504480280731968582266977274200130172108280130732619684799707403883003275683724810072691264603195566278119325370788475903712167478748721542310363263174834665267787503113397027154687929526929902475640618495483441259706727934240910845874001954066387627994095028378769119252589209987567724723861129505751093530962008934434709605830150868629347184005944511714117123763778000903384193813079937133207368238367546851462416734748650469573001109177447243684979685877263710280039626305852668946688324097026620942820401531103376309871448836979860858561043067906953280564959207994247449319498175069577365273188835259995324192306342977017862805652356029754267335250564799438427122005834869068818023801152179151531504964936229034235334525651895821369950873198339951589263360973294623329005198257148189896201443810743972325186016855930360996095820196210036861130262718818241505252392760626348114378176903272955069791243416024575607295635529369861688661814638584317813413824804069265531461321886888398866862402636831858279637231566898528121036479132464653647816236509453447843387138345518736500745954612932572355455483219255576874470706735033186040686155547663058429345400487859645997603966837842089226118359343392652551526536133044773689929614527525789856290005718241518504190433478309991105941275136341263020115034887259605473920224204361283609602131377731311052406244335115661802510452045456494796489446851396026623549868118167158273040239676585251815506642312895248715451730771755383990683129259787874805979765350674228592301637926351938114052719112247768815618830646653040433509298224535375022064237375361862923343139133177491119786254435206899584713110604472968972185471121569493933270958063354303227216881727074982402913500270902739893205091960157804798625329903881829884328400662554369539685439056639924881272977764747558254205942062596466500989228640754694727525046879412171001921401686051328671399261524963305057717528002504626403460502901656605697429088676666367978898096377324027679770016352829)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1399390646507127887741656013997125472792988]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 413 s16 12288 (Replay.Compact.unpack 413 12288 943546133539037234638587897328943812649985621863101036928235209079235190890872603373416541175872156457622374728372382858728842115288629719028201801824493967896542278110375062222813840327321848195758973497989670138658255244590059790783869599270126821015902189801767038201580292178511677590864529877594437574775825789649351273080025988096866657905403873855958618892087059407125124705954795386165822954387474930251047480425990662725718331914283095559295013229770086655000507188499128240950142152052223904425670094299204846911377048789448494240125645360325973720107935919001123756791236452664286541726080995343517161896796897579421025870589836389270901341525575485117202900437557827369078459766284421365067136706423510181078462178009160762956888255944047997097957786133323853649853792246265918754276325051816374693512302385635237509707545566451125168989834489198473252243294334403510740976747031162653307272362742598189213989181008200358944002306043012824444984577794247286806651069692957741874815017004454416500528058236356117780716675805314055130738041005707998307996676641103157732403439909441743999365452847366539266722284113088621400739289112172335020975077856022741734208983830562565769871325391311358632115202925776078483693086508852212692260482501014316312438018827773870271686708884945103570907452762031861183523458683911588168558593174102924786406910108500977839732522237954562924602477958944060895756669339102784572509654528633327969020973504719253998755544860424424518251346981032308049565054631217002014871590650761620371448213720529019208069197572282657651345060971990930915950829486370652332299940875679946104727022859518916290650658792186933738509026796676271612090710319436183233390710696186893722189087885900131583265052720421577687996670148245392765303649771943488866522408668007474077381524688967256758832195274869447001834591514667432523371253905205117759942229853032416375282935182168353754428551097774586535625027517804276150928323137443214748394309986848899055089988631243297574206087035027311166730639104008014548386542864376990196081363195404367052079888892715108408436695297095190885148995460222806899172893911160880326331724542907129780352317844831053187489512687679810883026726502991236470476)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680659216764326225755105050360654542878781300801536 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12700
  rw [show get s17 12700 = 231584178528552284187732611680659216764326225755105050360654542878781300801536 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have choices : ∀ i : Nat, (231584178528552284187732611680659216764326225755105050360654542878781300801536 : Nat).testBit i → i=29 ∨ i=44 ∨ i=64 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680659216764326225755105050360654542878781300801536 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680659216764326225755105050360654542878781300801536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680659216764326225755105050360654542878781300801536 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=64 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
