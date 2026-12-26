import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 37933755179011) (leaf 20342374440963))) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 7231862348606289805445) (leaf 39034206347267))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 92919001325701))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 6198790635083801870468))))) (.fork (.fork (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 112709673787525) (leaf 95118293082253))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 7527046280383705464964) (.fork (leaf 7527046286980976582794) (leaf 1171471)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 14844816416771))) (.fork (leaf 82814444134824463330082835) (.fork (leaf 85222151577731) (leaf 98416291111043)))) (.fork (.fork (leaf 116008477155459) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46731190509587) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 99516339626131)))) (.fork (.fork (leaf 117110136283283) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 118208171532435))) (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 48932092846089) (leaf 84628054252200188107210772))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (leaf 50031738724379) (.fork (leaf 87421711769747) (leaf 102815008792731))))) (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 102815008776339))) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 8043618171440365453450)))) (.fork (.fork (leaf 1286173) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663781805736230924) (leaf 6936696433977169445004))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (leaf 8117414157133615890572) (.fork (leaf 88521357615247) (leaf 88521357582479)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (.fork (leaf 106113677910173) (leaf 88521357598865))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 106113677893777))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (leaf 1351717) (.fork (leaf 24741763391523) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 99517145063587))) (.fork (leaf 99517413499043) (.fork (leaf 125906229436579) (leaf 99517413531813)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239321546787) (leaf 30239724216359))) (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 96218610196643)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (leaf 8486322024707362447494) (.fork (leaf 8486322024707295297670) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402121))) (.fork (leaf 97318121808009) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 96218878664867))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304007577771))) (.fork (leaf 95119232770189) (.fork (leaf 130303739125901) (leaf 130304007577765)))) (.fork (.fork (leaf 130304812916909) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (leaf 97318524510375) (.fork (leaf 131403519221931) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688745))) (.fork (leaf 62125695688721) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 62125695639569) (leaf 106114751783085))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 106114751783057) (leaf 132504104607919))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225878437907))) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 101716973625493))) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 1515577) (leaf 31339772715033))) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 66524279021593)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 101716973658265))) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (leaf 94905178124557991190806554) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 1548349) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 106115557187765) (leaf 106115557187757))) (.fork (leaf 106115557187741) (.fork (leaf 103916399665325) (leaf 103916399665309)))) (.fork (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 103915996946589))) (.fork (leaf 139100905971885) (.fork (leaf 139100905971869) (leaf 1564735)))) (.fork (.fork (leaf 34638576148527) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (leaf 106115691307167) (.fork (leaf 105015911243935) (leaf 106115691421873))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691421857) (.fork (leaf 106115691389089) (leaf 7121298999747529801888))) (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)))) (.fork (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))) (.fork (leaf 55531042086981) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535388921925) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 130305886871693) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 1744981)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))) (.fork (leaf 117112149942421) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 52232775721031)))) (.fork (.fork (leaf 52232641372183) (.fork (leaf 119311441748167) (leaf 135804250415303))) (.fork (leaf 119311441649815) (.fork (leaf 9076798002144061571222) (leaf 1777753))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 123709622493385) (leaf 9150593986187843240088))) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139))))) (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (leaf 122610245001371) (.fork (leaf 1810525) (leaf 51133398294557)))) (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (leaf 139103053766813) (.fork (leaf 123709890928845) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 9298167940976811278492) (.fork (leaf 105785658223678075989245982) (leaf 9371954918371161194702))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746396616225063072) (leaf 63229100073059))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435217571) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 130307497681061)))) (.fork (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 61029808136231))) (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738601) (leaf 66528037642313))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (leaf 128108608659625) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904))) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (leaf 138004481532075) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 68726792429613))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104127639781))) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 132507057823949)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (leaf 1957999) (.fork (leaf 62129856929839) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 1974385) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132506789224625) (leaf 9445818463007429755056))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (leaf 2023543) (.fork (leaf 66528440377399) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 2056315) (leaf 68727732068459))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 67627683373115))) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139104127525053) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (leaf 9445872510601273245884) (.fork (leaf 70926889590897) (leaf 70926889590881))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 3195139))) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3457297) (leaf 3522833))))) (.fork (.fork (.fork (leaf 3358995) (.fork (leaf 3408153) (leaf 3424537))) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3391773)))) (.fork (.fork (leaf 3440925) (.fork (leaf 3522845) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3375405))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3522875))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3227973))) (.fork (leaf 3260741) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3277151) (leaf 3440993))) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3211631))) (.fork (leaf 3285391) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619))) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3383707) (.fork (leaf 67) (leaf 195))) (.fork (leaf 10201653272) (.fork (leaf 10470088732) (leaf 11275395112))))) (.fork (.fork (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11678048302))) (.fork (leaf 12483354682) (.fork (leaf 14228185172) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (leaf 10470121500) (.fork (leaf 11275427880) (leaf 11543085067))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12483387450))) (.fork (leaf 14228217940) (.fork (leaf 16644137080) (leaf 17046683659)))) (.fork (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (leaf 139647641436176) (.fork (leaf 85772107743256) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 102264782405656) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92369446043676) (.fork (leaf 94568469331996) (leaf 102265050841116))) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476)))) (.fork (.fork (leaf 136349911810076) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 102265856147496))))) (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (leaf 125355600674856) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (.fork (leaf 102266124582956) (leaf 11543371820))) (.fork (.fork (leaf 116559775957036) (leaf 125355869110316)) (.fork (leaf 136350985551916) (leaf 138550008840236))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649520484396) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 125356808634426)))) (.fork (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (leaf 16643981391) (.fork (leaf 17046683727) (leaf 17047347326))))) (.fork (.fork (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 139652204838996))) (.fork (leaf 125359358771296) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [3, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)),⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)),⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨(m.bitC 33 3 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨(m.pairC 4 1 13 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 19 0 (by decide)),⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439811,43759407108,39464570885,43759538182,43759800327,151735020720137,81369497767946,327691245096971,327692318838796,362878838411277,433247582588942,59379265671184,393665164447762,464033908625427,464034445496340,464035519238165,94567933251607,367281180872728,376077273894937,499224186818586,57720213532,62015180829,62015639582,160547220000801,230917037920290,459649822396451,477242008440868,442056560644134,459649820430375,512430675628072,477242006474793,512426378563626,398961164933269543421546540,58794086445,63089053742,55033827375,63089512496,63086891057,178141555494964,459650896138293,486040249208886,521224621297719,486039175204920,521223547293753,450852653797434,521227842523195,486039173369916,521223545458749,25503961151,29798928449,208931102888002,208930563919939,477245766996036,543217001664581,477245765029958,490441517404231,486042933760072,486042931925065,490440978436170,244119770468427,244119231500364,512434432610381,525628572143694,543220758188111,525630184984656,552018464051281,521231599505490,525629646016595,552017925083220,31947657301,31410196567,31409672280,33021464665,31947067482,31946543195,33020809308,33020285021,33019236446,22281818207,67385331808,65773604962,65772556387,67385397348,66311000165,66310475878,66309427303,67384741992,67384217705,67383169130,60941766763,60940718188,56645750893,302267762492004626020765806,274910391472239,266113224183920,266113223659633,274909317206130,274909316681843,257312835670132,556418657849461,556418657325174,556418656276599,538822176313464,538822175264889,538817880297594,266113759547515,274910928015484,274910927491197,274910926442622,270504289996927,556420268658816,556420268134529,556420267085954,552017925607555,552013630640260,379611858025047785011482758,3723878398533908715133967536264,33649887875507965694090,2416744297419774144179768430731,295012731564574974149791885,2476109802223759500190707257486,27451673835331179581585,295005647204103767823323284,311907879299243541086212246,23909610725211147210903,6174249112,36780085402,38390698140,40538181790,44833149088,3490025634,37853958308,38390829222,41612054696,45907021994,129757137703083,120959970414764,129756062912685,411265941475502,398071264546991,398071264022704,411265404080305,411265403556018,391704363136410020340699315,391706724319651455163306164,31289353326164871090357,33650536567599693697206,191337842970809,200133935993018,186939257491643,472847183614140,481643276636349,468448598134974,472846644646079,481642737668288,235322603573441,508035851194562,516831944216771,503637265715396,516831405248709,110874169543,2079965361398734984301899256013,116241502416,2416740668871139603660973150417,111947911378,114094936275,473913975381508598435877076,3644784427818549221701916823765,295012731600610359648587991,2060145022143449308805405741272,2139382855178826834701491671257,116241895642,1911606725867492890238977347804,2337464144601039569515252420829,2416744296976998214624686018783,251485055297462513474867426,126291426936989628764777006963582243047,2535607094701117628934593089768,116242747626,102286266603,113023684844,102284234989,110874038510,101210362095,1709784646780773366659653855012440492937458,113021522163,478750269027835068952154356,3723878398533872666537954611445,3070237586602510439716137668855,37783490022612003590394,267197401387339808018534651,113022505212,102285086973,27747218134252147839231,67797605706495997883648211980384342276,3119739471842978618173023195399,102283776264,2416744297419774144189433155851,24015571433298488652639064568369421,111948763407,28883300220580992939598538756722960,2535534551181956409468373700882,3773395998924588214412358717717,83493163287,111950074136,2535534548968130914852006564122,1911609144309572040648746340636,2535534550886862543085429068061,2535534550886916610467797373214,203122561411852428332896543,284125610047548079492993313,295012731672674566863458594,2357267556681259363553881133347,101211345188,34536232493505190301990,1822452069906183584195434549543,114094805288,101209903401,36602664210315653419307,24339961175909654795021939850645805,101212262702,25151356598886822673028006196384048,70456386216624323759461067773664432436,30506011840789780536712606355067189,23041728506159402222755218484400438,111946928439,115170382136,479948568225676996370370874,115168022846,24339961175909507221069350174232895,24015403004544226530929624579445057,3733781919438559667073520111939,3109912123005168590539379773765,2535607095586705433272448356678,22717170333583424789525594194350407,114097164616,4129908222390964493305439719756,227305210955793596409876814,27585315141253940271372237661835600,101209379153,276871759909884336914338131,2535573237251068093547833954644,3723878398533908723922275438934,3723878398533908688737902825817,116242878812,25475914766626949163759140548284765,2535534551182082505856134975840,2535534551182082530045391049057,2416692306967892101700038824290,22717170333583424735482398665904483,28558900509164714133691705498046821,115169988966,24015403004544226548948421135438183,30506011840789780536677421714018665,1822460534600818436611307213162,3763492480381408725488492253547,2069166696128345225447508863902661367042413,3763492480381300654490599133550,111947452783,113021063536,257527470516024240295743857,3723878398533818651929728487796,114094018933,113020539254,24015403004543193405159708329283959,302259497341767517918794104,2416716485041508486718147039610,4169536812676645655884194386300,37339633152170875228542,24015571418791378817272311907094912,24015403004543193405155310282772865,295005647150053944082469251,116241764740,295005647150034184015810949,23041728506159402222755220095013254,2387025268239722568324058222984,34831632655246777520522,25475944477188039748974511996178827,111949287820,1246944813012393125806699218289617168830867,3070233959382329738058779627924,454574557099129818909020567,20609434051421427402014807379874206,287123632921345234632269049637967237537,32470161148251430588835,454574999821002989960434085,37192743583977506771368,37192743713720954687915,696981374102783361978372380764608531009965,696978714916565614411619260651752140181943,29856974733472189105270564448539064,85080409535713575534448343484636205497,36601258895891119215035,83086161844304760257265753474571833790,257528946796050265823351235,2476113429001218344082526769604,3654553752791684163433583874503,4540129834176254410,23909772878986988360139,32321614270791040504269,3763492480381300700669818606035,256314707179050564649095636,37486702611429177889238,27451565702741574980056,470287197922664710911758810,459410703171527897864081884,276870726549887653323346398,30506011840789780320504635842138591,22717170333583424789525594193957344,680637185043761743939122031412482794525153,33060384698677232177635,3723878398533872701722326700516,85080734133505069652937873131429990888,276872497779647279658537451,1911609144309572045044376441324,468280382616925646485327670351186534470126,307101694414609307515425263,307102580236693209666753008,307101104046732557605081585,2515784335084931067627383493106,307100218765186210025378291,391706724409732243803738612,188758245818256041771140290495912907254,32174472685761461817847,34535655966782998516216,33945288098829181194745,33945288098829449794042,34535439789602838221307,34535655966783267246588,34535655962384952005117,29517817271173190390270,31584104809011551474175]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 32385936072209095950221195188226551651211684338715920118771500658717595432226211326064423552724259351345410400788125276374424107889549503763043994219703894511007710476607280195295678293595542251015866266075337423547765521025260187039065860782771231909970389029068432217250246250288358758339583129217207593868612364723183512760651734972999165579182056942305079264968175222660036535788349490651986603333806780356449063413457030339796637980677834625324730626434722068612517069371422733618848666416041038915733264968465085353950184478874748407546511177666805038003981275090794564333615612466258867032496774813921329428618714236923404223002161984311299653976493408419375793847920216385067404028254083859650887160336739970763924032381076773928534932854558299094355304898232493598923927990746802442953135734626726136090274086254236019908491349806718574115815191116585810895126198536815055560249977720216258947634291192160258558994662778427872883502983989599837288016400910043035506484662286891942114986121046760427475766672594307995436997356609011811897770959187856756906485300820680967350944768739115935209704060732470416282988182417854443937156400658119313493288118985046192793825245640860034295856171877031726054075808044112469811050499713351572562093219936367933072674561079133056508900467206792433411119506418980126942019698555649788699929510722369773687253143688086582448343528601762191491936723273126990379589623651052869936249498546732483248567742953339886591275653858366354285368591647309216202242698197657403301845873632921520405750436776790284816036137931415940799251397565702669006802128824840237790011727630075960810353278511129690319938962577868233924119380757934899196047410825432868811572086135675372530025464018270552824294510124904687787429046472202417904203929836271000052783254194630590625494546339209825013793291494905107376755189061050545313282748800452328170960630279577099717303286320110991948210461461191640622568379467696992736799255420564750573630412085120127611202145233665006111442729082472290010010040685470051582096214282999913338672905778614126760377496817828123553234138574448350651833609946737347213652639260288327484197206160033765064599625683669671648835689344671522546538856393298243855837971308430225030625426280269796753828582986459834871694732461550819125267961871682068404617719324275902678052330476299248230145728984343046111278495268650587669022571540375438169419061430828661200814729058527444565981192181975448547340302344411591942281831519247362291702186785612542400652374830899165660960615707877810476522010497902274648123824688506618778079565727474677777918904131226842285168683653976057248485936068290497264046177407290537171100486834445554085394455960025917046452314825432408133125408818023386417827947774746861597153138549594569112539179397724870621540411668582922329287018740826359295221051303046124763335914480342029034466183652697244292749503081484894530320880606676293487474305806358752115937851245397838010467626365164079035856867220159038841935873906816576999016284113835052949502756160934026321046538085324552381544893505050828905273969650744067237461418321442996774602550554553361572371217038361762132831777202137917584445049240057730566599110620388437214949873507827569226467488109287197797969978946452089965763908927235786521916363463611016074054550659520856827016662059236474483655823311094155221201920321912140003768359227679459009819081174601313168256214723468706447119892845825714477671047928078141884140102292452834132318613569833374584845912300562701410187219001333880114537429559588624098307713401206940340338773945687837635621200099567646966686843341561626979920637294167091213890722183693229790188488900143679883158652665836866982757977972591861208395170766424843001564358862391849128756153834899270767228651840504305880220235714401232884685238185904788734718929301134501336269318041990154351700159866099886682930010744545573217836418387796144504501402341643910380596634818538634412475378475600086936428172463369113566785883331444238588719564299469784992461982437364108827756330465541858924084199637242985185628375057994158540824369638696079817043851562912065361813985717134925915576637070719883512546527122094334778321365514943507135354851712393175098845232531653734978725670142372406278487306582083496939009827958750241055230133250)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24795162540335207420416,29517529023204852634113,30108185121534821667330,30108185147923906335235,31436639013189729227268,2515800055105154712158668263941,285340291935891636538872327,442485446296811935570006536,423142632894712303955415561,285340291935918021595533834,253902021312832249476518411,3723878398533872686328894493197,3109856503562975099229216084494,35049271596843900279592537636475407,10385831787687244639828752843969046,4090253029095270880087980479000,113023029785,475123491568991181428036125,106579530270,484794898125908214825685536,307101694414609312078828065,307101694414609309931344418,307101694414609306173248035,307101694414609314226311716,307101694414609308320731685,307101694414609308857602598,307101694414609316373795367,2515777080644479526331164856872,37487999806470862344746,30255578934535570723372,34682797512225863111213,37486918779816197952048,2515704536830116376086276674102,24795342688717003559483,2515750476011261731994916753986,2060145022143449308805405610563,3819512132756705863,2416735833167861145145346495048,37487134913011061199433,2476144861072528324441068769867,2515777078578137912323472298572,20447046011897116604632826269274702,252573927969500865507000674673435218512,37192960029468036305490,249913038346299138246847887147439755861,167502525477800362327216208234809528920,168830941998918419530321084560934113882,295011698492852656843919964,302259940045597691345867363,302267467019820483630142053,2357271183311054189456251097703,696973397598874853089400212353379520746088,3109912127876189896508756791913,3723878398533872701730917552746,27156778182317086839406,30507259808873757314894949487710832,168831104377037492515044982320885863026,2129510768264001333967905722999,2515702118978477146827927196280,2476109802223759500195002421881,3723878398533314149815147074170,2773168248785530329362929947259,26714110365535969743485,264782796933714012697236096,295012731564508993519981185,2179001772729533281170834887298,411048357058066173695496836,208709403989753979929430320979849417349,11330009164135965909091151233473085809153217159,218840368692951995351569033,101209117323,2047364697973484414159784232609026472022669,3723869935315049452601081598606,2179022327420179975438831587984,25151386309447765522154606459916945,28883389355890008650011861386039955,13203092067130057774983161646336515643766772375,3723878398533656513547049144984,291384330143556117121471131,24015571418791378763220315990954653,2535534551182082510253644616350,24339961177118137820708011818652320,2416745504574418062178744144545,304682365432396758633714338,3763492480381300674281539539621,29856974723800044570495395517993638,680636517184281176642360187802761217315496,299846662153940440689709737,392916535835196397548016298,37783490024808610927278,307104498914214466222494383,305890702469599640033039024,2228553227175809090344280789682,307100218566825491315856052,2515775873342153523180559340215,295011108088942715088802488,295012731672674566862410426,2337507670653596706381431476925,3119763659953010982540947657407,295010370201160965587342016,2416724951802412899960487547585,307094757591989314265682627,2931643918988356115240302416580,20608780311478317908179814772052680,2515777078577633504767160292041,34831632655242214118091,32764840562511371801293,20447154954256206821151155791467217,158197361104602996403881832455363662551,28042438110221288936153,27156489905753658495708,696978715159984189434856885181354175927007,227305653569578170133058272,227305653569584767202824929,2476166622032429292946103636707,14929656121781454110424799922885350,3763492480381156550297638572777,285334978570979689565917931,20609275574547022384217226527838956,696978714916545798906591495885681783771887,251482546378121308857996016,275668145689535280325759729,2287990063768852693607158780659,28883300220580402643788181124977396,36602375944750834127606,454574999820996384031806200,3892234614885201898028365320954,2535573237251068093545686471419,2535573237251032038360120005372,273244834714925284021342973,80427868191265314913304215336900891394,3763488853161210035830299431684,2535592580064145890017490768645,2535534551182010465858578977542,5620305079047159135321445132250311042361594634,307102580236693192755319563,252573927395094269279154839491598783247,32617663014660034663184,3070240004454149668973682397971,274454203490631046900323093,3525804365175551058874964513565,10142413177601617588666006243119905,36602447894566155883300,309513494747086293048267557,577178715886279451109385750502753301631783,19797493857452180447155474391044907,276872497851704879334331180,454574557099165003281634096,170161792894519448808782882688110367539,3070233959825051595825124315956,2515690028687263336808105055030,297428369414349415783273272,23041778062448813709110373809427257,23041728506159402168703226862932795,307104498662037080103654205,30830500685096632955841576960922430,36159095574643086365506,295005647204103770776638275,166172485720110228386743467371007906630,20609087320606141968902744828744520,284125314881608709078586185,257528356446190115056554828,227304768017763046341251918,3367337155682124784364033807184,307102137334656255869784915,3723878398533818623342425707448,10142403270453787094221273487938498,766340586849233481541581335804735262988072521198965728,2416692306525116194132773704673,3424314775642584807568323066883423244179052023959362817177667477509119]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4931137060790593997877438952850941619669346248913430953638053689819248798161980680304759596051000160701148471736197817197036678890043165162189411829217825814598846081715016682367179147730362339543006521042523861074717259945657209390289669979816325605338394130096188740801589651694308581282873653453225233331889766429885936441618042990516322831525639496759014002354889049708985976986456796584586929509897815248285154320099620374174640143756549335420451693168499299209696713546041242882346199822456242044031534062776690931670932959387203544327745701699395179044986593288948235479484961406751950415806911586408513593685916629496431309817127675935682371709556230271423289168419095331526606553839064252279578560178805142180970866126449809289784970272733357584541593932570965410867797176415511260344388116281939972523222582439724176417201900561932402860171229882310719115347093005503898053760104264364058179168260578021907637431214527969829774890311663879002876007029286181279429133625141178626292986842956207775415508152578210495870397568996520351692134278533741178829041403638430092017698446609380168776482234668431547886745719606167771993436705692927623794745996849680152258304040029377541792074435758356738741995838627600326748802951940112423471416252635101645654103225972781609731945217912072014301928998035562090300193681811498470275216206293576052852511156184337396666689315956080463653535634207140365475129582780052556476299325311981184964019714305063700018492461250653169341553418784149612360871385452946139139146684846049483905894440432438867878243589541468665082682066866828294217996077732178551786274162039258522374129992783620561399856954878334626569596432906918030181379746414853867145271265485964180835178346882068022729060203977833294516343542888962395835562548309526984670482893321737128983204456524773797731547140796840743798843589127382141725479302486357558967415263556620953348577937601167936135723677635880301164433317052621051297284566257425187823309756574900842528828617486465797433532899686641456320004837335841854659329081468982962292527367205258536971616220170140187315740717794902659065281194870908609826051777193992042914279369301526330552334057633629625410278545377479830811824379220387393232111634421731776058944819176907120900836929170983679660505247334561397457896074424649367706037500198815348502150514251374725047373086532397827112129739004650724720483366150157694512076451800386715006519814024818703551862146024456225479916808690513828499996302512907510079257885504399243652935856611144672917630159860164606024387748020583550465525280592762999969068444428134212846822958754343859918173206750674737361927448719582357965386553160707066647287888264731166307661140632524555383920886574471585967508292696836079789389605687909609568594155345807839773218794572169011545153651019032482709586791042247071970023545984625185887355448271366399814675743706664438813255576522903618908220567690997079317205155260776916687108683110540062710961424089804020345788981469757827763151820459609263633971386284264626936046183963423891048530501324774996935507364712361695177807683307658259567439746826362909678447989639027722186705808551525122209306560368503898152179259187210090998723467459171825349766057666463446388233804778958830079357121147378170404048468453338057115792430031273032489828730387961518641858427330896767977906227974769688179413257764461624700513045120909176156744627778099216968335493513098247648174758884251230919468308244067659958970214930127430663427184202117029038867521439299112454212548786113927282167618)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3723869935315049428403235820607,1383069723563105326526659681969003862889536,11419364614028237485015112856794698523499795537,2416692306082340262380816700498,33060384775652712027224,27894846130026611872858,1990830052235756898354532095072,243021246520722781740602466,3109856503120181183866148918371,3208861485036234814373688153190,10385831803404314033131170755810419,76513318013,34156845574283226654767691946824836,85080734133492976262689068722957358215,196735561181581219042491285537764316297,33797912333214169732235,2535534551182010439466004026517,251485055405562098671293592,51428246232531540616619405099895790622778301637403932234585363,33797822254624552359189,276871759909884328860095766,295005647150023189973275928,307102580236684397736039707,307093871986212386994328861,227305210955804592599897375,1911606725867474862646596965665,247857539806734889492550947,37192960029470452225323,78432889818080562102233055728447395117,33649959941898096776497,31436639006588096058676,2515690027359007691508469929269,47815762257045511869750,27156868263103848158519,459410703171512495842432312,276876482798848542256010553,264782501767774642820322618,499298908349725261288805691,251485055405562098671162684,2931588307957733810748174931261,3525804362961725590651708675390,2486073775323033812326495163711,3525793483957514632296224036160,3367348035571725408464978875714,3763488853161210071018967536963,23041778053986333224013949181924676,85080409535713575534448336886492697925,80427462463825733600299865420486710599,70456386216586847059251190246918001992,83085512351595613066579389929799947593,37339633152170874705230,226095842306254599969641811,2515800046102675309004882646356,168831428895557296886517689565476492630,10142403264408420504685349713515867,307104350925728376260302173,307104498914183662985483615,307102580236699806736520544,19797890041790804217986280237176166,168831104377037492515044988920371549544,168830941959268064004752074595253556586,2337464144601003531920529036651,2535534550739288608085522748784,1822466577016127052733388952945,168829562418680819223996103355870942580,1842265156787323341012868404597,2505823989943959364494886540663,1383067064701247641230471998904477912339834,1101550599175946048341196394358428996023211274939143549,3763488851832612035582506210687,3763488851832612105955277444481,227304768017760847317996930,276871169560024181851690371,305885389230764286928852357,295005647258153567937762694,9244743501107886287295524361774664081632241755830385939847,307103758846492565115540874,2515800053039209502877232862604,249913038346299138246847882733287085453,1383057759293941151012103422054820044805518,227305653569578170133157263,309522350085040771729626513,1911606725424771032469948110226,2535534550739288608089818240404,2416716485631804297076852037013,233350430349677100989060502,2535573237251068093545686472087,1911609144309427916661892879769,3763488853161210035821708481946,2535607087174017274570175190427,1911609144309518004047871514012,2535534551182082523448321283485,459410260377623521054332319,2535592584786602453677386995104,168827371819389077411726388915272095137,2515690027801819636663746237858,17850382522200336675386873988289955,2515780709045504048093026260388,28558900518836120726630940724336038,2179001772729515266772325406119,20608720903655501669429467410273706,1383075704196442427207100710114431355262381,307093872184388361979368879,19797969280835569518415182232163760,3109815400085126236027799639475,37488342152589369742772,295010370147117773816501686,473917517606792294112368055,307104498607976291046987193,1383063076692632808609997996229732446705084,85080409565427757056632295203404027327,1393965407391814183294103068859648699143619,22717170368644487329777069427561924,284124281611710407660213702,1382991288806503280558897086103778475775431,3922101130210494577165067490760,3971618731781909788161032459721,3892390569267645450567488509386,3932004650523480424322573669835,31886463543443355724411431713412556,1382991289131061448299171240866089973978573,1382991288238635397927005713024977178072527,8337536049812191710380562327283134299480244659380365170128,11329464653190863045254809303907557439908812241,8729854908274305311146529996000948730734698303168887002578,295009779797226828402890196,295006385145924310243317211,183777976978065778931406300,299840317266700586930935262,418006371193955868368282762988542542897815591528427094185420461544,24015492194255641885658020816917993,295005647258153567938287082,218841106670827722264286700,19797543379889455050746396897711597,2515800052596541653117212497391,10385792183279755500077183667574256,24015492194255642137883793501066737,309522350535468902308550131,8478229413858084077733748018515656926976381090750273986634640763105654596000283275049098980136447]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1177097070212976331591169706722327531024564916548452413333692843584485851343614751225334586498759689598235610214282543134459352651554202383094472809986000766591773262364714806806521068648567011456341843304807719440190953675668564951430222393024334568391906289285062597370444775274089103799023842927345168214529246397112936740614469702467583267663426449047547306157550371542335861215660519059135452742376598937619163570886640417883058998789598153675621376187656343763990905492907200468949501543542309590799521997265342281063578261275742055663116625544074573263460179121905092280452062684078358700207273864853554139021505073134898606788887855923680794065417673751198864816535057533504515398189000107754109033206253219607975629909263040563107300692815661943292953795772547277709753065799171965214690042926554263034066591914665541214603234762233914586821609045270969707086586316605825518961243962944722097137511005231503768348267454798573846951548568515951943151738395837490338407476140061139591869437606416110371191554404606624459921817722394807158918710269043102417356545914755972119913273576225570954051169944353427981340915606334174417073881355875653434649766618723389512044886166356007458258795294888714053208313806501231204428793676746808558386002965988537407171605065267844073920605270566336991031875873416392806430141204916626143599397230339464494509509561934923261609206724421906302842192013534202179088463873426283351982344929456320217294272534657113311309487249950656135169211255215404956249115197391293034980673039984927024070535974300382067226413507318628699608550953091760265650402450508104484063716132001240675039589829905089317287884607673672679302232627439364580984004339221834906729580625922927644961888029340264621502316507364698582803567267357680784370347849515959566195861386086458918560058022905007664835545162110938866052425314777443969983586657703139194138821360370531582795891192427726359926179671100720403789714212663504800298746064401917680252156913553898634469562775762052334204624847232013182410835628041502972362624715426854498193854332795260562178447996844357002369189566937797999261671012541001498897874287144114531981704511098738935545482749129893962566040812606525056262975908793132147446433760775992333494964640897355457855362878415578723163446544663759694226669903232077032038111532393289535565156818874743754442076057965189590519131054286866329242492037089338759552545207040848886957939220010858139790030411226290201147088025634959196695751508748210995581567077692059032773940425756834612664305666008927520187528559231001977257432939454073726688854993866887162165920202720017039359608275545050225546043719133405260378571674990271168233112840830506288477703870485481000944120457436258044093569268250713739570642708738774853205612322568371816883852807134895606605831957777717369896380113609583832029817079394438449998996441681265810502140290245960322033148754182756400641092884955858171567848411797870595427720507398128804769713602254707204965790265066145620714328351284931609960835068456284818098791256252836994522215839321896479216259337812852651441624094795618645213587204499518531263166633365940225307151137784651014585102374682038410081190400450180105967180402101156264982745450008789633477916205839001691130967551764731039901445751156266763146532758335811733774558910541516375801972157928395195307767197008092290426236676092695028244136092573533941508553915466006620299462064)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30505942512520507732433790361704009,307103760557867024076281420,1911606726310214734813867054680,168830860938545403116965148258509723232,162184315222353895374032518914072778337,22717170333582096497840501618284130,766340587072442409267480366495758590422290900209866343,37193104116044648715883,11419310155558386279198849672664795923077011053,257528946742000473761551988,10385831803401509659648809564411514,233350725497602075847038594,31436566948994058131084,144901268014102835470890397018098177677,29856974723800044570495393638946446,1822452069758609631605758138029,22717170333583424789534391629158063,1383033828970879661180992029754499534886581,309513495017328662728185553,93547434918135936827201046091793299727890096297836,1350402617231190600583404881035552682678125,259945322245334287285589871,307100807313386578793240432,257528356446190115055900532,307100217017585012958992249,2535573237251068084749593450362,1911609144309518004047603079035,459410260377588336681719676,20771574454571847300544948117411709,307095643396065411756529534,303468127941406178757711743,31436512846421143689088,1862055270683437321935680575361,766340587072442388664446431829562560413281465864525699,766340587072442412590550355958048272681808550910728068,766340587072442404615182381248553035258966189228660613,766340587072442408602866368603300653970387370069694342,37339525052583531091848,27747164064665387046793,28485033816619727230858,34831578539479455078283,295004613916182279050860428,2931588309728621241824291493774,3070237586602492414321707227023,10385792179652536075982462998845328,168822178740067797598511428582590519185,1383064406732281535836946836243865944397714,10142413177600879592720896649566099,35049241881443711800614141754644372,22798626846204369433636498041345941,6228439061330448970158292680773206161448152606208637998998,766340587072442380688186021184312862021986195460560791,37339687182169042687897,421300193161418301346093927455968797243125719715061335866176411547,20608720907282869514171099081807773,295005499630151183516178334,11329780472450942478991497670694869408529782693,307100217071630416103643046,1911606724244071301171686971304,30507259741170074475685187367442345,421300193038654021378343830333989067728214641744670003738523178932,1611746115324234760197582178687228717078454,1206051633392360156067799689934961923402085666827747208035009896087601679631618236028954646477,17971569783712216911072489050071736099007752629456028460620907959000577130726326835167,1383069720641992635616733213014530707822560,340167535111974135264225400078908287020549822055859260155409235730592059660272,1536052456326495815644246933945765915834872504039671475599435341349806542560105995057673050111]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4094037526416845999166295099665437129079644315410869036896551724239568047248302741267606141849407701037258536406384863097831279756667202279715151975616738100182427399912355296439842455087338266149726378575550622951412711130592105599724340895092420086027738367972572820670268432900147778049136387784327363144558327199336763793415676813925090970466496870766528595206591192747809657192372859759938451205084045420402903021192345965126704895813519993391765585188480267870764159733633005995035102674874042524894537030823344633108781061686873431495474601934526201272663134923657461204319346693420046647358701542709010721770272039363447194553104193568493482641819726877466937366828515118375517743591842636715942608116372907047348613962260386594263477839401336193190042560018628389656826584907812195769920282491868016153402351726740206074321087177961290672137044042037047933922242238382434142974904646622485925133818687259860922593724725477233422298799388297991534932729458670320248234652937163392509085796949510024947957487286579238498563607101366021186396431994229791108009834480653911147255134063580156344059386184794169783022854939767665410797361593685185867160777786091970660306980465393246781601187203575356118730642265783306767854559992877234529943226574396159388438042167190184668126105839208755050450109780767630536062557092226181014853721863301902965974580109929600770394262548333103900320075888682532309443078063429859533775484199844342535833647156950668650097898627845034243136792915487234144020479139010241197561486102491638986264956289944611368860481940644367939131083364626210116566056438614031742483288533654824342297907951793460413160887359957939871491578667434951197192164482106861501559582254290671123872060646852223081256715543010610958434154543552306707701630412397461025827817488813099971643117008552821886765786134801751800559023698860409047862331072324491177525863476387719020756445877647791842758229780294041914940556736565566188445858848960249001472831158737522469087796540078981383473224420886874366035813893512152159866475593466962671963161182692883570335017284791080089787041960274739461946593446869662192356601736627915138998535296951235331944373252022832075804070014979498909453370909964748292068985442151747140402415994438772272321144434832733724758203841675036716096291445628935983698407244613802417241835661979680128977391400871608641127637274422729675227084705191262674737434523284081458248424527974553762443626558028201021276827388599946241358988993891710205922936650801254770387462904320656129822348974664066845944868880948101843255689691004329334899559892388462614920806438575527366052391673972973256344662439057134037693657881226423108457173611350592590223700795445119865779362886808598346075983291973363574514198511061295780297052204917242780841607698593768311007138290864110946228884921399880487606394611526234175884784567600411346763221482254085476904555930465641826489486219078110349726217760739587306652678193602102382980820681162649934054968339093611212351012225110681263243221136875323776825074295474953310139087334265260903459536141144175945476281504531374825403720142611468946997511557989869876022291704129438596224552)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3070293210325411388047329138776,30507259813711821812625897051363424,4468072241212070008,307103758846492568337291385,307103760557867024076675221,36601366995456180852890,299836627053095747364755649,19797979183146072394007623774640324,5709671415985387303434368606771769558005455052,168830941820621201589039870310636001487,309522350427358332196886807,11419364617354309776242358724718151347381770521,307092838319819180570548599,11419364614026777042584928545662219167867836817,208709403989753979929376268988227950994,1101550599175946048341196533011340173444645951165176211,307100955878227854523046293,180784176036588914836150370941794523543,22068380863840977474162800867187098,577178715886418113692707796806582042565019,276871759909884330202274204,2159197151871067814095174736302,299838989010817768354093493,304684285605361614123309497,1383072377069495600249447207535335232477626,25385530366486105659859,421300193038794719776129533924582570843448256356241478419933272558,307104351340303661748001263,231612230569150453719649884857750690605818961132963329819564426824638999009790,287798469738956474367152789074908453375]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 31806862032427948260860333230963546429026821053349085111211735546158876160320762921708883429341559247914474355069532943107140939355418425286993167727747060876343413948524034335079442895020957543830695769587109749736820936050110753786838034763883634743956540372677628212761161581930214727356877450882578247706950813042479217537824231663597474338400403321288031703815862155376591251110496409968373719252401321228536811568786988685033882933896784072631676543191121529654849279354179444960670007884117712652463522215172395516542200530690452840132653467178961330782653573618976015941770778469688787111097639603429911543800095624829942343583159533026707374579567602917805610307422178046530999743043387716846690960744793842632691345926693921741300868341234580073080815245207570315412302866517903630137783219667973343910192099976761670291043496867014913981696100983457066070254262096198619979068733978513517843827205500722010212340436847511941874185256044107975446292965547809429024462430379245791150267247072649088673824099329600500583051009004953612216536919466143614176383159775093088846384321455641980608935431491533092524832460653373973163472942584949806433001477332636086059171393748224944487778491465802950753734250452288303324891466890210129195467293271335590766664697008849261263804778933164775562529134178820995179080364954156017139406795288275603317965692553673560496140861528587119773087647519935525555545520500730342548019592243143959196075405953759015658274285409916786866058077529509781295637766676090643875090557031851664282881351041042802779373054014971996310662286471816206121544071032491672577954743807092413248039198350661672071150283900015649519311145194014934389663716945467542507353706518675930653165269556649645014392692843154236210373883045688074948390463086382748555989213633562284494073733256839423040859584317751825909437985804427942305363346687574738906528055525080138484756190518326113700063599241027626661954652880141563122699990445136917090718452946887102383179176590880941339390184611376486365791585075370623477979166873955289164181733693926433281344051616036477861755620801279468066454199406933519356949554259885503468427609308242344533341728909895503961720824965530358466539157332311234083814717579330294334496171614097506694461610951191960561567660613939265661085929825678679186105529489492817480491284740021502474638990072094173039317592723772135888438122016773877218862452007542089621091920039542761575890081254454610078372793604863452958277555163826868306413592115360760908181526688380058465042289213496259432714566628107190264012384911236997834800027833859134073703577385102280088422595964923506536751535467636242338474799067444436474467011805678561162831767227688645079057610108012281097855660128781085734334721115823421983388441662738424124928627169898098689708474298820442685510645105796341404689564291826786284761047787978719421734887595146983427012576055106289312650110077335341501034053065968305996826602540967046613305985220740646796)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [295005647204103772118817294,252573441568038000027763231499122252306,1911601889721474546360600402453,307103759549111285078333977,276875449258699078823483930,1633520199447943741531267661533531899828766,24339961226686310358480019850041889,70455412472758985807693058785398692388,295006385127916516320352805,295005499630151179220654667,94231501389,147561671156641343425593460808686705232,11329998259146405385098863897445412664860678743,30507259837899193362654200898230904,1383056425359871680457920214349379871251070,27451854001304628009651,15416493386689754300513593473178312,275658111003032741124414154,24340010752750362258767647353641757,24795018356953785473823,83085918475215905487503445102160288550,257528946796050267701943082,2535534551182010465854283488044,1911609144309572045044108008237,30507259837898602778609067725921070,256321348637542010306763570,307103759260823715799866164,2535534550886862534286651202369,2535607087174017294367827958594,20609433981299893590211894980844355,11419364614026777042584926479032379159250443087,3109852876342722333381017639761,252571818460249173965397202936419720020,85080409535713575534448358878604598102,229723357364614671102090221,766340586849135472909154138606486383673501254927424499,168822178898543472377138632430257118196,1638841090027471652714579095282313921338361,2069085621009077349988403161043228683049978,85375940148618845651062407511599821244395253088084988831865855]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 74360281625621689795552382817446454298845844237208305178630062151185540075190794984021174138665310108615958903864183012844771589181885011467041665939917166500029665484084971328614978635844156753351013467867596566060438802884821116706320471939776428285779002150089151355721880625570882000691574906397582461788780792292440175021321654260354888922403144465999329604424455744322841837283657226886893242037007505745335083611146803677559447716531717094113765204928725377965443169602335413411686286294857817332617514211766850218812276139377594352825284591454645579931589326862348687363437679549203670029284351406993153298865948597532482838815438949971696025548940122101236786942733798719612266588420470819799190006239263883777688870990415686585637299809967546148238860420468660615743138334196327279405144228402862996250903933439463067521060204860604967172010615241855082579711009395128282494744035441073215808061877517282534904712577585213486615073067400043700898187008504405582389438840092784842422209530274269726256306931206522582252091668384588516717120546605663741542837265472152343039780157842086576502593262827778187733772449591785028820641638659083548352904502583108266068443525556692622008649735353916314071904154341259869151711014101007760762100375872042788977602927109767730999490097872398102637100957229229666186781727353652441430539003357248773809603925390213635931629985799089045526820943085703144496794964338295681773752076050589486962648535991324646123616168683580601880931265467064542688799014705335238948796412248731048948294356352431315278189802106716959739664958520854911032261060899620948690774010600518234306571298879770682149822722603736916146033015147223325164561648253547773537014500828611864383169956278365455406548987136893193833314699088001932217730085548218560612374841657282500128271063946665496198575217399193056939072118954502309661709583905710604399584611696590341334819180354364607009930530690720901467955954782005768816140594780609080457067457976072640469033728018652857820879961360601795025605129785669791070256535608401004258574208502297604777560336242821919569182353945750193145124734671105500366692124034374757895218990227168235287593479934481452889448005471561635216559243846536045858574670162005243396452706514008005390360124488941991161997334376380375806371309405322656039410178674968171265376656648969230361581342413957623185165884819860529651884583291644332935894040347748530826533859947200765896494601457170360612720086860432323847546763547692795536312068842886326132163752839144066308119350777087859092090754835817811584894845479187698085790179388378997360706768400774616680694945827996905474570108317387632334330331829212873632168920812173967866874754814019527314692442014275531207247670666141221981345209203964065340511746861463338466795531472090148359838901863153151033220914028783525824750043525147792553600573032988648343814471971474569305496735599001465992523746786477417722618787211471744879043866302717548596046861422126841524428964963847864708261557872595403243863900817595799137748217144537772295032376343485807613541124049070591517)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535607087173747023408160873473,302259497341767516307954692,588075060921531483399199931770689956387850,37191987073785223617594,93547434918107357532855717720217981102826762706071,30586903716127367748288533996117144,2535608304954274070974655569053,167502525319324692124102191981284433056,3723878398533818643129607953570,2456354751309061566943063710885,18499736590530773621099648954539176,5709671415984738177134914958935709228513500334,2476164204180808097878546816175,197400175209253154515704488907918056629,252571494337873805696006026174830353591,22717170333585490824870647099399354,2971186667128732985183248456892,227305653569562776970370243,2535607095586705448666953325764,19960188946001376596152325422390469,168831428855943215629385511972611497159,20771574454571847300551545187179721,20771703234185855911282160548388042,295006385127916516319829195,10884043258167166261410153625189545310506032338,3723869934872201469844639751385,2535592580064181927607917911258,1238086333625290016693999672540,307104351286022947009502429,10421547426300356104113739687011112893806384953331968777440,196746352562501594857970170831886392547,766340587072442404615182381248550968629126180074036452,93547434918107357532855729810362107382019196165350,2535607087174017287769415785703,11419364614026777042584926479032379158713212136,459410260233473144847768809,1238086335986851560501816892651,766340587072442380688186021167383030372749951245196526,80808811759,24096701077766579878466458955324657,275659882268902548737268978,34535655960183508999411,30107896891158667107572,479981036440854543984631032,2486073775323033812324343782650,33649113238778796219643,51428246232531540616619405099895661873386847734798132377459965,15416493386689754300491601089568000,15416493386690197022331776322149633,167502525477800362327216087286110657794,36602159508052907957508,1383075706873878987484433260498953950928133,20609434024825060181235466126695701,3763492480381300654498920668438,11419364614026777042584926479518796521341164824,1393958759223435822679073894143108028833051,473936407342930949948316957,478772110621398263814036767,484816739719471409687567648,3892390569267987759327565749537,20608176129029116718100327363124514,124238968637767310595222746235838135476328299896100,168822179037196383554560084697595419941,20608176152003577861867237988048167,307098594694979823435980073,2495977296375096620244014636330,89893234766345910418460086647940982112835218087213,309522350283243140362935598,11419364614026777042584926479032379158712556847,4233221793421825120406697340056842440089727407322583293300208548355379,168822178809398489445789752105040485684,696981374021623993657352540140665047915830,28272977357804779463732363538350315121577317376865614205115677984395140411,421300193038654021378343754088138918484345787850893558718852799809,421300193038761778990591960903613470775006073350426512191651552582,15543233678376962323100535503846169347985729189879590823034702772580392867604214717799,766340587072442404615182381248551854667345471817358796,295012731564574978445974992,4090256657201417730233872260562,20771703234191169168076929601838547,6277862089297448216743126158752740944904753523066771578330,51428246235524695479175032140885690792209486852127360728931809,1897367392932881495180134679998602763325244614183130776876694298962388509085375995,1377627200751338289775898077377539645513215]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7219705829386179909697844001824824929815536948156756434776958998010392799944331423547636302014308286408115409961739322069039772871472230122527417053083005801878583366528119207708570039198269164304106547840669891501511154721106522436020626028532141085872344564252552536435470167101623548170357730205567438942451391238634998372606671343717168519208866395745622682411378637949182447329804295702542775560324744323896644017153722932975029946658419363754644951999186523682884666086564507101281963492744402482129858551188897413979190046885084503883173881434790487017806318206223471205461099566041591819838267348689957643567230676090664867981433543952940944110031522958540719781802005609015906514916550306185096506286384755800251821802616257360229521372747498758083360626695978736157080681774544014525930513736826110162315990053381683160514005637375942046597484830469223936142325407010022938620935410307852778836960487681450070877586929489485455666304283382223652677791505496410765037375516607449665031858121556028882066491038233524461449697440480386237913805099070002972519483890564700604385232653540379954081066934519627711895599272781658627496172769394372860357619440163936682871254174726027157099368323454971390761422321784945419713142559919168776025876571851097702587562644586543620364019652502023495968018724477316433698509574752619229591360042839567935600235022747740205865140038971965482665464694879813695937631610369123023764925702127515231675831607438462489217390081031049223530496836032049005741428314144442043763229074899157812922266300691230692483127760452135444276489526472497822936294508890687443583947601375523614802239087148991849699489132618664276645203313035363198977513180455038243371084487020622396903660032539997716000496502366397820176701999392944387744613762334758169065200985070886302924386214789717272564656866419201910297278310417191913982624204968493230819056430541277239051485614995563215902381688286859216095349147814658779729627458813953812993575719677893475222999501748800081480574604646729327342603688622641791548196392161722504195655799235947513040419666861083450434750281529491894879454540660509562136356538810893281887568622293429248791993078263862816981041234479984637518349645385126481945299790214049155527568313714516610640338780031008265796617074377651418788494572615090519864783580343454299120296985143186022685006852613277416485927161058790007117964494302776039163252167487822935273237675974147842790752274347813241821123601799326328614242598058019590775081639572614359363669726537339749268388984383293193670248615092497947707618262800687900223852084706382050239688554040694866729561054822229478107453916271936927815077403277636606572242076591701863008816819575343556437951394940635866753790063045278158821156317552847935795269536048627342223653807635472692035630008150351372694682989256372869244008525095283805742740792644237033777266872809895759138877195002512973507106079043600854154343221470619970582912240602986907897801656470945225841453337153408012716069087602200704125145155362401269148736461431063729091720196692668518112345905418374644081632300589112853979905238296925303463426640256794802852868417838250348655142942866930665171237248959779610630327799746511731315815426084719594062668)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93547434945366504469626755523504756912735129411120,93547434918107357532855717716233448354120560516658,17282494877266779267425920506830392,11419364614026777042584926479518796521341165113,307101104046732561094745658,307101104046732557336649275,307101104046732565389712956,31879811257309774585405,284125610047548080298368575,168832483749252804023084728789422251585,252573928345834637449756245240507702850,24096701071719736882810317157211715,5040556491926010680226363051236885457994817122,8337613918620320839598307209342621275919398361426473557609,2515713000344213650977853480567,2515751688774688768862722137827,93547434918107357532855737065392872682082065424100,766340586849135476232467645756383586910637430562070303,6228783310372922391151426221066871194949366887354915036969,307093871986212386994331436,20608839762826596084098664660672309,6277862087468965282283020184119442568888380570002584739678,51428246232531539902892108919769116235436851677017439886614436,6277862087470214124014137899015368567783231103360699178938,766340586849135476232305376569989430166130507485257671,127330170293310217666808894244528156969335230152520025379631343083124059989108980914233306,38483182629837663376695127777851381173079861479018193081562670070132473431914912653373415090820067151862134382571,418007978524414778118970563117554984158982289057539863159651639295]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 49634285769999228103139322362896828930945261171783364742079169154579490881849206900782388324723900403040985542864561867526372125303263610276716046024526887659639410998740028050616283623197304783322086245577259645814470479784826267900420210080754588812267400611699935739069113357868914324999575712536826932849763841433828253495606212732607024150270113765682875986037019965676286824301115078408627831281358969633644410015511929788747909172108207283364065030496733235168648241196944993684790624169787955324787486994961196914502951451717133128958611256651543634232843555734210806588596757913608513503424315065509660334112370038477829994358088317688718900921054821784250930510590062285113455039394036592790755829912795433902951381145940818713597708917172878839661024123128517107664797369996102479351181317042442089074335909091016362721325052788254490847006532452976501441185359241476580533331617745882354493479975506369120118079884523895264751820858782370387614987037211024130492244953638847911646969042862238254171289649007015024105408710054127324914769960413469089531092633539575186816109339926508521315064623552847500889653793295494230224313708289125027591623112772709178615802669148334225514542805533364620366832137719307041055782105434516431264959196583436782117932566066717263870393939628523895155095160508395296806378105035626131311853798750135244550768568831614742791580933106650072110845085158039454477112742901989842763127525747455045676142811205062196079589318252879659844663089089929051415581089823823335875789324615901779657315177996742527536164992340047576540522628402639429247774861057396649304718755470990314538331120281388054658783919477821983502404145095596363598941272732087026373657695650195250343749935736408213032937653793455646082582112001080898626191760641202931127313742053069557609319509547350554997522905689777430392221046963744696655228696699396810781318343468378306409588576135611154986397968168798014058240347737864694904123620366514636335711349759796585945513754237483386923419762254026468115252588635676188502468545580351731167272416632585767307499830486934534489626347598567564777885177817403689827494388417595139939877049785967308414733129932871602352933715622220025579767052388962785868498700969272659172665541264203701494245202193455080591064942909236169774030150826031959892226662492781438603220405275446900431533834801733404877474055379751847796122689173762131084518428043816678956663519346298307891181752036937097552055061145042841532019403691370625059585097391401660113130696748779335808070290325794946249930120804876224792895423470693354359621709029413482568882850824529908553115308471289368417768407654183205937264374321023324398351580648918699242539918762577159259927948029694779934683678374237646227153308098439027473915656763826096692253703892980300032314697031764111449408194665457161404097294081038753359792228325808748035635786770333732518964814071081104957664422785959207257158779866910532955671519314324)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93547434918107357938513839913180925606539390853288,93547434945366501548850832662034061324796160614575,2515751689512630589405142130872,170161792894492847865958852557067460799,170161792894512194073940210303453044930,25680894418056071520481,6277862087468117794071789891860910538099171709458159739113,5397422868256576222942592220829287417857188078,2515789166212912515728491356402,167502525477797944032098395521333764342,71786506460147886157128891323620040951,93547434918107357532855717716233394319724614754553,51428246220538820969036102794124579123271530557620430050730241,93547434918107357532855717720808276939589317009709,51428246220556360906613513530798919901090232397647380225106259,2515751689512612575006632649053,10385831803404314033098185406980446,766340586849353260934818764520798474897472411617960381,421300193136898380730498705594360272856967182794720255205495448002,28272977357804779463732366828200929989579843490046963379947051283030909398,421300193038654023205354730483426629792550251160357365880678425070,14319487142348816879799821185833270708477239442072396637690017788685003584708894792425659314250239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1133675200207959250159793884980982845019234739416043940382096585639830219094799492413733603596143093025147576631679632315446736832991381930732517032039051853780065273462149604828354991121451055318417776721817271210374093792500907300632404070409179235901687838577761918241961430982777745702149397428612214719206356545764085825146041143505726390337978567274434550214659120170543507789020435617761115001049191947545930724595669675857462111669845880360233950055137706910644678207320453715911621097231048288102079049379558985100407269998327522003419767794307058400379958028779309291134082123990037588078000061638346901009342843905255331608854561635700986834078988485790337365510961707262146847604711571553761691380009190369118887562692767188550893286413395283721090699273386137422542226470990029433359642521363858218281351860554985010020313674545765182594690183773689820304741884084685776257078148785770410882649303449860908066443598001737002237000973654753144120944912239002636633954076210100803216971232463895914429820825237518569006880030549018080324098462061396467914790204398179378201811325784305189628513291732682548466908834433839202272632492831998355848884475984864167930910821235671787698868311080355910958004632064402155732245494766139199833904672694524559785081394865026410922599288102451831271742608291819156605592366138169159570606487868505252181989218045533639607522165315324786673353755812897411694208688538336880704777261252731914370821056388702337233551919300631653736117691785803013813017315301306581757919223887034220495421689560498097334522044103303234624600260086174497407209262825018271847170463637053483502180155398552008077931544851671357208560916689588204171532428500273062398385731436138529973775038158297835222317762989814834572849777923164741051773961933770462143371249874750936460827434027841016802891020977459551078474165394157166690778893646895470038256374533981784748031443525509458709162473082435867795386494250861612071730025114381433487354856768526970423656499645553627479473405537030434601281099867813778028835062867307897485897735238054491226513587327521329794803046109850058681035960662687487104168518063079384899925517792071026403570665288692069571130099664729522500246596019513852627593997757430103343811431103613001148283335722175154495355470642307946190970314339089248406768762659504764230623866834905575139364115855773176028249665938660930740397230011515401337886575887138836231124752389097260245469964642237084307896092987511869591007589961363637592587310854447964086195124180241964126198225687659716048126974138434643924214735692493114903454059451580915809132468586177535738938778971901010571717422775384733470095956248367164659227277479329400397967837203591385865143010972450319147678113206937424126261649546899143487163775083868503827924155079310359980144638128912465471922276713165225692773490978666125794505720962766229216441940245837846328993597937782361194413)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393965406985690556956167783085007221531423]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 288 s9 8704 (Replay.Compact.unpack 288 8704 3439994997893517567380558310800087957353437683233099839772358561982662361828775193213116654937299489621759017484409233353243603803877939051065952293051003506832786378964832485150631168174338429888646612352243595292631544052605278272019995003346087658190457645049382559564763466354395314375480935585010690878110732200232213629049204696904542428378451053408362065877626530532067233750494882033549068405060260816104726909345616889935693649399542418314970743182152121647192272419234065853577369924808413734429909539213042041614799633368615924622043325424323011204768515237184479926344791319484887259335856388535010128939077137513734108753628951309441821190983204901076635205974067797936323518920748761138267110186599153386620157742530462906049621487370819589545746100647718100490208916062828026808084152926092808699218632068930934082890139021166894590738634145368724104508369835030884245677631896580725206303032389507644911881558382354419610066207059115006593956312863456637076061349234586558051697205116216430728181329101814411297208559522564160630365407811218162191884779028878784871656955363238494353694882554817468030552370606214154635209857375954095299884543595331446228374138819184452864535131268399321021744154129064007535877254645463967095457290056347978080035305301939737653901298403864829058095744109282435571125615781773514463462276144899167625901552467012621747449818295080513255123235410120905344459282490449336324487492535475371073630452902405372560454427816923337637384983288895121207586220282540879575890198653858809204455157170118583556523246324483578184876968)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 145192424395228510680400453865799379636211578073654892291786812772559079079936 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8991
  rw [show get s10 8991 = 145192424395228510680400453865799379636211578073654892291786812772559079079936 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 127 = false := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (145192424395228510680400453865799379636211578073654892291786812772559079079936 : Nat).testBit i → i=55 ∨ i=113 ∨ i=126 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=248 ∨ i=254 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (145192424395228510680400453865799379636211578073654892291786812772559079079936 : Nat) < 2^k := lt_of_lt_of_le (show (145192424395228510680400453865799379636211578073654892291786812772559079079936 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (145192424395228510680400453865799379636211578073654892291786812772559079079936 : Nat).testBit i.val → i.val=55 ∨ i.val=113 ∨ i.val=126 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=248 ∨ i.val=254 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
