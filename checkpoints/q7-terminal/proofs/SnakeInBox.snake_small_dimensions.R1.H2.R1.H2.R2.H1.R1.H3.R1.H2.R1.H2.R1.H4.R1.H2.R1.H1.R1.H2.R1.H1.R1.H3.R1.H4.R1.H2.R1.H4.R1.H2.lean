import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20342374440963))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 40133852274697) (leaf 84122371432581))) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 41232558546947) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112710479126669) (leaf 112711552868493))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (leaf 1187857) (.fork (leaf 114910844559503) (leaf 6493974569610265067656)))) (.fork (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 86321931657363) (leaf 117108257235091))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 7822230218758660702340)))) (.fork (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 47832447000599))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118208171548823) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 48929945346069) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 88520954912905) (leaf 119309428007061))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307817394313) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 1286173))) (.fork (leaf 121506572230805) (.fork (leaf 121508719730837) (leaf 6936696433977169445004)))) (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 122606352326811))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014166282391) (.fork (leaf 122608365609119) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218043535)))) (.fork (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 53328528744465) (leaf 53330676293649))) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 124805644050563))) (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 125905424130211) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 88859811084653856798556166))) (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943)))) (.fork (.fork (leaf 8486322024707295297670) (.fork (leaf 97318121824421) (leaf 97318121824393))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 97318121808009) (leaf 128104984289445))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (leaf 128105521225897) (.fork (leaf 128104984289417) (leaf 128105521160329)))) (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (leaf 25841543503907) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (leaf 129204361732267) (.fork (leaf 102816082649251) (leaf 129204361715875)))) (.fork (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (leaf 90673421238059478307651620))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 1433647))) (.fork (leaf 97318524510375) (.fork (leaf 97318524510351) (leaf 131403519221931)))) (.fork (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 131404458762415))) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458745999) (leaf 7010555477762724118670))) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 62125695688749) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (leaf 62126769446929) (.fork (leaf 97318524526737) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 132503030800529))) (.fork (leaf 8855301943827497320592) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 6863008549520194945170) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93696104703966975552176150) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 66524279119897))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614182553) (.fork (leaf 9150449853405433594008) (leaf 7010609527555859234970))) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064504365))) (.fork (leaf 68723570860085) (.fork (leaf 68723570860077) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 139100906021021) (leaf 9298023808194401697964))) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 34638576148527)) (.fork (leaf 69823216705591) (leaf 69823216705583))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 105015911243935))) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 6912925767))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 14430036103))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701))) (.fork (leaf 57729259987013) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535388921869) (.fork (leaf 59929625469003) (leaf 121510062301387))) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 62128917192781) (leaf 62128917192721))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085556937) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 1728595))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (leaf 51133264076869) (.fork (leaf 51132995510293) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 119311441748167))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 52232909905995) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701911))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (leaf 9371954918371161194702) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 141302345490649) (leaf 141302345490641))))) (.fork (.fork (.fork (leaf 141302345474265) (.fork (leaf 141302345474257) (leaf 141302345441489))) (.fork (leaf 141302345441441) (.fork (leaf 8302034753247350751392) (leaf 1859683)))) (.fork (.fork (leaf 63229100089443) (.fork (leaf 63228831621155) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166782115) (.fork (leaf 57731139264581) (leaf 107598678076773038304280644))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 57731273252903))) (.fork (leaf 56631493189671) (.fork (leaf 61029808136231) (leaf 65427854647335)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 127008828350631) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 66528037642313)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (leaf 61030076801099))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))) (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090799) (leaf 132507192058031))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))) (.fork (leaf 141303419363565) (.fork (leaf 141303419363505) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419347121) (leaf 8892402629997261095088))) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 8255365235))) (.fork (.fork (leaf 7986896979) (leaf 8255332451)) (.fork (leaf 7718330451) (leaf 916112505662633731795905560626))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260727) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299993))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956185305))) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 141304358887647))) (.fork (leaf 9408965512754617893054) (.fork (leaf 141304359002361) (leaf 141304358969585)))) (.fork (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141304224751857))) (.fork (leaf 141304224751841) (.fork (leaf 141303956250849) (leaf 9482770506747171700928))))) (.fork (.fork (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (leaf 9482761497348356702400) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3195149) (.fork (leaf 3244301) (leaf 3277079)))) (.fork (.fork (leaf 3408153) (.fork (leaf 3490073) (leaf 3457315))) (.fork (leaf 3211559) (.fork (leaf 3440941) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3522881) (leaf 3227973))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (leaf 3293511) (.fork (leaf 3424585) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3211601) (leaf 3227987))) (.fork (.fork (leaf 3342675) (leaf 3490133)) (.fork (leaf 3318163) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3228003))) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (leaf 3178857) (.fork (leaf 3211625) (leaf 3309929))) (.fork (.fork (leaf 3342697) (leaf 3211631)) (.fork (leaf 3457393) (leaf 3482023))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359091) (.fork (leaf 3424627) (leaf 3252619))) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (leaf 3473785) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (leaf 3539325) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12483354682) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033491552)))) (.fork (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107233392))) (.fork (leaf 16644104312) (.fork (leaf 16912539772) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 10604339230) (.fork (leaf 11678081070) (leaf 12483387450))) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14228217940)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16107266160))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 95667175669776) (leaf 102264245534736))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105562780467216) (.fork (leaf 9664323600) (leaf 116557896908816))) (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 105563317338136) (leaf 116558433779736))) (.fork (leaf 123155503644696) (.fork (leaf 105563719991326) (leaf 102266258800686))))) (.fork (.fork (.fork (leaf 105564793733166) (.fork (leaf 11677589550) (leaf 116559910174766))) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 105565599039546))) (.fork (.fork (leaf 12482895930) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 14227767375) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 16643981391) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (leaf 136353669906516) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (leaf 138553498501216) (.fork (leaf 131956697071716) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.sepC 7 (by decide)),⟨(m.upC 7 1 [6, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [23, 27, 51] (by decide)),⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)),⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),⟨(m.upC 48 0 [50, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 16 3 (by decide))⟩⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 35 2 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 40 2 (by decide))⟩⟩,⟨⟨(m.bitC 40 5 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),⟨(m.bitC 51 1 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 51 5 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 56 0 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374274,43759341571,39464439812,43759407109,43759800328,81369497767946,310099059052555,327691245096972,362875617185805,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,50583172648983,332092513292312,340888606314521,464033908625434,393666775060507,464035519238172,367281180872733,376077273894942,393669459939359,499222576205856,376077810765857,499224186818594,27651706915,62015180837,62015639590,57718050855,62013018152,178140481753130,230917039886379,230919187501100,459649822396462,512426380529711,442056560644144,477244156055601,512428528144434,512430675628083,58794086454,63089053751,55033827384,63089512505,63086891066,204530908565565,178141553659966,239718501879871,486040249208896,459650894303297,486039175204930,521223547293763,450852653797444,521227842523205,486039173369926,521223545458759,29798928459,32174977212080062009421,477245766996046,543217001664591,477245765029968,490439904563281,208931639627858,490441517404243,486042933760084,490440980271189,490440978436182,230925091967064,226525971714137,244119231500378,261711417544795,512434434576476,525629111111773,512434432610398,508035312357471,525628572143712,543220758188129,244120307208290,525630184984675,521231599505508,525629646016613,31947657318,31409672296,33021464681,31946543210,33020809323,26577834092,66311589998,67385331823,65774129264,65773604977,65772556402,67385397363,66311000180,66310475893,66309427318,67384742007,67384217720,67383169145,60941766778,60940718203,56645750908,302267762492004626020765821,274910391472254,266113224183935,266113223659648,266113222611073,274909317206146,274909316681859,274909315633284,257312835670149,257312834621574,257308539654279,556419732115592,547622564827273,547622564302986,556418657849483,556418657325196,538822176313485,279308438048910,266113761120399,266113760596112,266113759547537,279307899080850,560817778692243,547623101763732,547623101239445,560817241297046,560817240772759,279309511921816,274910928015513,274910927491226,274910926442651,556420268658844,556420268134557,556420267085982,560818315169951,560818314645664,560818313597089,552017925607586,552013630640291,3723878398533908715133967536293,2476109802223759500190707257510,27451673835331179581609,23909610725211147210924,36780085424,38390698162,40538181812,44833149110,38390829244,411265404080321,411265403556034,391704363136410020340699331,391706724463775439332184260,33650680691584670011589,31289353326164871090374,472847183614153,481643276636362,468448598134987,481643813507276,472846644646093,481642737668302,235323140444367,226525971583184,508035851194577,516831944216786,503637265715411,516832481087700,508035312226517,25962752079892577304348280902127833,25962752079897299832976133247766747,2357267556681259372349974155484,101210296542,2079954478262363281442927644897,111947714787,86177911013,114094936300,473913975381508598435877102,494455678061052546466844912,2416735834053376898483818205425,2367220645020199975997378334962,2416750342639204063090515775731,295012731600610359648588021,2169130895921137032381904654582,2060145022143449308805405741303,2476152119350389026202514690296,2139382855178826834701491671290,2476177510334592010144664064251,2436553755900015486631912182012,113021456637,116243075327,696978715322273208257674721511243397075206,85080409585223917500413821525277937931,2228553225847193157073919119631,291386101679666085457367313,2198811229291259196762999066899,2416750342639168027681126224148,102286266645,113023684886,110874038551,2466273990020326973536880857369,478750269027835068952154394,484784271504135513069195548,3723878398533872666537954611485,3819501137640591647,267200943162201960253231393,2198811231504886504404969623842,2466236504464184582819367489828,67797605706495997883648211980384342313,302266581756288517379789098,37192869928888724754733,111950074160,102284038449,3773381483992360453135567819058,4169529558678970041954773569844,295012731672674566863458613,2357267556681259363553881133366,1881880445346907620353327534391,1733320387077744279796490441017,297430878405763610013012282,3773381483992360453135567819067,24339961177118580650671964993720636,1822452069906183584195434549565,1733320387077744297390018793790,3763492480381408740881655828799,302266581756288516842918208,2476152119350389026202514788675,308312391481982579375968582,4120019211105230444888229417287,301058836456188620449812809,24989077542822864908519858592584010,70456386216624323759461067773664432462,115170382159,479948568225676996370370899,70457359891139638563532955323616923990,115168022871,116242682203,85080734143412216007620653001469497693,3773381483992360453135567294814,114097164641,37635771961429442105699,3723878398533908688737902825830,3763492480676610742045980365159,28558900509164714133691705498046825,115169988970,696981374102783336583550534367036677165419,3060318349957280364977865232750,2476177510334501825987165655408,3723878398533818651929728487795,2466253429425821332610513899892,3050428127827157216482003390837,30551267229869704712566,239270126800780247130634770854611947895,305893801864919384413311353,34831632655246777520507,89162305536274352924797420116611270945748956189055,3050424501049698372594478256513,111949287810,18824344290380910050531342291865989,285340734711801393967174023,252695751842387430690394505,301057360662648111433388429,489630011036498777707057552,3723878399124258614864468775315,32470161148251430588821,454574999821002989960434071,37192743583977506771353,114096771482,23909826915584906826140,28337117550869238256030,2545476756236518946122540257696,33649779844097590301090,35420667275173707649444,36601258895891119215014,2505820363166608626787749040552,33059484033738884518314,3773371812585659403318149386667,4540129834176254381,23909772878986988360110,32321614270791040504240,37191554706249824997810,34240472037204135481780,3763492480676610709047746138549,2139403409131531717223161401782,470287197922664710911758776,459410703171527897864081850,33060384698677232177596,165507547441353430251329131416137732541,18986494603095681106561907962909118,159526751795472830563459061978601591231,20203726376568192189706408900137408,20690504207055832279881142931001793,18661936430520293897093844433605058,159525534603277172715763469695739204035,160190878965997856474571169771571352004,165507790949137519966186398012692730309,168830130712437795253562650970319196614,152878826756483258314748750289635611079,160190878817418451998093105379275411914,3763492480381408751883483222476,33945288098829181194701,34535439789602838221262,27451890065298370400719,34535655962384952005072,30108185121534821667281,36159672105764133966292,442483380261475680100225493,336094069753274360757031382,324003335781555780356018647,355439244338615427194229208,1355849128051295154458222360946421075251674,285340291935918021595533787,272040779628476411782599132,308303831273901288814711261,253902021312832249476518366,406213243949297436000260575,3050406367014830200567182561760,454574999821002981101965793,3763492480676610724440909189602,3723878398533908715125376586211,3763492480381408787059264885220,35049271596843900279592537636475365,696981374102595161235098419262847787504102,493255017607924786206937575,4090301396164705704361229619689,4209114615680069486109910995435,113023029740,4169507793586349827613654258158,105503953391,475112864947218479671546353,475123491568991181428036083,106579530228,479956833592163865285169654,479959195063670864927068664,18986494603095681412806682624102905,18986494603095681268691494548247034,18986494603095681016489915415499259,18986494603095681556921870699958780,18986494603095681160605103491355133,18986494603095681196633900510319102,18986494603095681701037058775814655]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2029437941144882267426499131460011238582814740169017218009679097074753568200905744545032874591513667477305673001782496931656214436227471888391458216374221039640314769678227331976622353425000453818510494393636828357946357454824210990327783217052425265840100983828394288559977624682143951026272828651898535495946063207415947465274699771003679164666793871480574722049877105455397713732968585766279628517939239584035463864600181683142652307743967907380309492440931994808526537343239987264598415864008016232878066170256424868167923166748800156843040640233579864231769919661472667390713613096595251275246896097720103005928144003436022784594670100644941148623347902582975400375874273397186272974484186450402955962419129138002602606507854121661607237994848562033210823996177729466884664943586156963114866221219295945816240632611761935851179374308448898312405607800764244290641511946267609404468890657436339790089306029923454304947114117400138688004716414337785809130736557755057603611936477061450378639340362594438789075088389243876459630081104119189873322004464612424811034753354009294384225228940427393405677506496653108219068708276337699940182545861088038165242755138836555733261729152266973899028255157611591236752985710078432384981766125591475556959637900634570069406314477759336309936982260961260006515443307026332752210654302833655649157445240316153084956584801450719531995426293895545637084338026054481295550475322557967039899682725294112856771399005459266000069794951200414259803115329621417995187846646650372761655007666325296608511543468357012584406554234123214549861904371870144792209986241413514340431461357828656941980329529676626059555593677576470321273521044437389524264640078854931976645383504553949408974605721563808214856884896782185292556343680763695376487130074959612922771391211224472403455096939589506379910372001691755284788941311142758793065440260586667611242048771839577116807165750251266390713697756258477813530191933569570985124359431621110408572977795770933617026779196065478942053589359918764847307164773174499311250283432330289653208686090564935783997396266666909890651233082792310338320580958306904930438534288427127644276592997725552385164560275420755410539186258918387905288098487095045434212921429748453722268258464353079574207156449744942845055652316991577879098660725283376289579743213049406452387512335428560555926996112494700401713550595135284917527750616370005738851033596637047245996954946154941253930175476837958816082685517963433039212732401300435916887200321766322528876605640785779558148881676689762120153764022793874903221736981369788676347304997397300497843906996688294408520057171982579201405303748253619601078110129190341233506819866235064404502644279098428441854940025901984422875986921922130617273016813848298916404701028998782429952730197689772987321998858742516910271883420714438934826185354801923862167496272997699450542785750693441957684600184054379900748722534837008695571158645537152028178264874531626825859083187258661774791084530818200046328031495211564997235170687432081798628300400147580183664450201504893805674683586056458576313838737590571316777987137923912653635906187379645931647299535594073803823040970324536679875079456902897245517475387405027851250137212796769089222988388011995304446390150144259384321558792679366830070879159566464356916280552978684323316747021710659221511740955045197986110005140256366729340112138766112586796506389607063064126098574680311045729881479040983207345799069801362098701391781284126718930637160206291492243022317672020213012542268855363637804906719854857197648986313743613377189487843158752361451067994969140269545022749511949810843727139741921187579412286866118090325615890311196018292355024097338988307333450873363612304676770235118279708166943611227988833914519912993865414027141823923822404808826891155480296438050386345442452998670789365707003818071637536656976854498128402062577055934261041833776474511210225540005795529235730747501424081867518699708286578749122871897819192521296973821390500546066998036868612267777744198416858464834959715053702426247336239256000634929756756945294147096713378682943491686704674005803151546957405833496243239040954265165247101782701700959328910119865612685577433980471447868511016479360989307502678170219152211435121540281286613244808789177111539858102160411865522972476879221779938929682441946288438413288092377872918446735219514833243487979620533250)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [18986494603095681052518712434463232,155537363788559820510398865570173293059,164843257971932663920980463605958545924,18986494603095680908264985893507589,30255578934535570723334,34682797512225863111175,1901686274688182558914579763722,37339633152164432024076,35420883269812655395348,127620005756982878926946826203801522712,166173459780896683451945461498086232601,305893801810869576514277914,291385954105665107338072603,2416750342639167902335458447904,3723878398533530386369204687393,35569448322215824232995,140913746048323500576255467190333706789,2436534410725430145565474787882,2525695107773648276458404778539,2416739461273719756116578144812,34240472021809630515760,160191203484556350605098829001065730610,155536227854773729830474377730960626227,20447046011897116604632826269274677,86969785356982128619325365503026678359172157510198,1165259762715436262938150600399437562614327,2228560484715800079741590737464,85080734133505068915752721102109676091,160191203484556350604810598624914018881,37192960029468036305475,286545674791597047582167621,249913038346299138246847887147439755848,167502525477800362327216208234809528907,10437957580782038692158967830553806145442255437,302267467019820483630142031,2416739461273719753907621892690,27156778182317086839380,268409573888093161519682134,2545499734240176183113789084248,162184639830051325739460439622682808921,2129510768264001333967905722970,20690543825972792672494057892319836,308312391481982578569744989,93181747276587707806742429780160126479323373474405,2238410805652363463629657444966,411048357058066173695496809,18093969492134259008233877681738346,1388519560130853821529954436256943968490091,166173297343346817027320409715485774444,2099788120866915185882015339117,166172485670591416561234960056685761137,2545509405499051036976123712115,29856974723800044570495395517993596,2387020430027524740010880668289,28337567983399742739075,36601709328421623698053,37192005138780329480839,34535493832798366831240,95841587849,154873642315725130079751093982133457557,295011108088942715088802455,696981374021623998488333380076312666215065,37045314008291889779355,5397357526731373475494443725714463767805498013,160191203484556350604450172116259279519,1252381353243166987067086429179252154536608,295012731672674566862410401,295010370201160965587341986,89161859379798293406496371026679961021219176420003,10750249681328554241829564417880069763125908145,1045471727143305119693136066512453514269365,285340734711792596531974840,167501795152571698843898967619329725113,34831632655242214118075,35126023839124121129664,32764840562511371801282,2357267556533577324573147828931,2179001774795568621825156584132,24989077512599129068293971209982661,2476109802076023400422259462859,28042438110221288936141,1350394638698753890551278301098552587326160,3060342529211758617482721497813,227305653569578170133058262,272040040677724198036312791,1165259762715495686478478233692249775641304,14929656121781454110424799922885339,373576969978889226459943644,33208084954392925541088,85080734143412216745436372754323116769,37192905966481298559715,696981374021574484513539423709204224545511,166172729079313701009882182610144006888,2297859734160186512993977930476,276876482852898333780480749,91354290268974837373936433299801976806453754434286,4995938666644892466818620050453484270946292464,2287990063768852693607158780660,301058541308287839143498486,168830130712441422031021494857843315447,760343313363892000081560370950926174164904462369133306,140913746295951402985378804932923855614,85080734143402543567127311523435385602,273244834714925284021342979,3763492480676610735434146157316,24989077512599129068293976579216133,37193104124837518545671,168166327991091002271165268520165151497,152879475833204656425334485398448739082,17525824341162468728607610947965709,261155133526676654541411087,222466703393909317098967825,1355839822481560997338314745446390539457298,2416716488878863553430177354517,34241282748907394601751,20365559792351747081704229398352665,85080896432393560500852723380489982746,3050435381382074904257051628315,2466267935355065087440246280989,229723357652873638582653732,168830130712432956302990702735888454437,15578584267402455360178822909236041,127619032131997261742023299252925207371,2387032521352242679496432882509,2416735833167915194939288621902,3050406367162404153156858975055,90989450219102953293338343603173947961018752406353,89892610247468394522094920044792678376759388509010,89892967113843396183912817010577406999518642934611,3050387024349290319090063020884,19554233678300153756698561294373717,301058097577522590191424342,2476149696628070683185024570202,2476169039441184532649277723484,302264220284781517201019741,302263925118848729359553374,168166571459265845841873014477941347170,272040631477986096472167273,165507790800558115489708333620396790635,11107056167297927869964516862147932039728042863,302267762492004611255800688,1941294314267947965133415945074,301057360662648111432373107,84046380527319373798233813948850142596181767459701,295010370201167567222084470,16414045439516299805913073099222574590314287997,3723878398533872664338930373503,85080409377227021309879242989396693892,89162127075863596990073748124289783428492035855237,1312287666956358569489856204459975477269382,90989450219092318171297867778732287832784870544263,89161814849089287120796877532545438759926131037064,205376111180557190199366586613709804433,160190554269154231890881619857917055892,275656338476170452218155926,287758586387072645086876568,3644650234838800546445638767514,20690533973231791058770271480026011,2268149173217337386396398392226,308312391481989175639511971,24339961177119318538453712347698084,3723878398533818590357076349862,2179001770811017847711100736423,7577041123603494397702881666298206970994190773380704310203,15416473566350498960768513977291710,247857539806734889492550592,1862054061462415769924861596610,37192960029470452224964,24988928959794414822660988683817925,10437935785427914231666911804370011940642853830,18905483822640881710549869168137161,37635645810052944597962,35421856179289668883403,37340443892473248224204,160191041225248088582771866898244801487,36750039923142027219923,127619032042859534284377846314314732500,459410703171512495842431957,305895129976440694243202006,302264220284781502705275863,291385954105702490733384666,272040041236183747312161755,459410703171527889005482974,308311652477198167364375521,302264662988605082016060386,2268178192159897108293098443747,10385831779219156290539107523138532,2486073775323033812326495163365,10527198669877212556897353305854571401780630502,2268179400643084937144448979943,10437973916995486092628093984321424017269167080,11107056167300686723362879178325175932919976937,24989077542822126984707113854211050,33832257685096954331390306088162283,20284578701906152033814639065142252,4129919095638926503969087951853,10385792185693475086643932345177070,85080734113685931944702105397190857711,9087618921352024811390322480583664,93181881059284153255264343097161392058687651812337,83086161774936595842370646887915394034,236630168396478300087043061359214990323,169496854308714830139764693340192052212,299849172784728667197674485,37045548195469024039927,211586961295173613380834296,276871612173775768615228410,696982703573979861394791368157275083281403,76332696033346138392311299518212678246344170055511867826246655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20677007432752637122919290219804393142144659926914850804865920416818321900287681703731830236715156236630353651659890355824762760515047484899765993448501143553975049167364202138078270585580755361030386671394961545529849137028676399807718453721355899443973712859124650758062101429745635781149665812414199604262995202491170770006339997135594913037185090224203429334123537214076766087039409586615739030736270787778163465242285710107243164412700717948801274739747964571318450554662532707599865430269501536325597352507541980128097417175239530516568665490383230340423216282746135802516560310360438906424040844980839859122674819513851414702565952775667061715947737066147260862320323940361533705788014147635639167751763123094931226262247542513589368045063249234892710967402200483873086609241690313066700775819512358270035346786784236239050376710052601895215571904428568721661228955241096500155449655697737322848060092794367467693393233377915420821475721388426905257784997222116573639854576451993606678925037576013789527032205144628240665964436820818714529915485316341915598232057075393229844211713496985678890925796247769329450808425655337521911767707962197311409823578459151931979933403984053883088254376152009639615389852113921883450117501151641676563472737213311950020942764732138826944737677220261310835463672649437575994787920602038540976126552632368837623216974632774346860553762098715991570589450063467978412545713140241343296031354717402133304092698326310133093160341830097489678433451148329174367878533207611600295676739708567775058256934119490218763421584223108686897680233966239395075683788637567640311488826042062309981673726868742694117109386149287885535790887104041420212773327923166669788421906990461294062097077159349401355727856716037334689751520933420515820621945702883183970344350272838982145579752065771469189088973551251307538136965427695552442868045339942030766906081146318338380947718137493042515829852824349434542486192378175345019723760820056131262982801987158136724843357709900255559785078132373601263136494821433154734505563755374530109095492313406253862403214687577675065058463211129897680555433617312112986892022852231370805958905521714532354011386502540088524466483878691580419450730468343780284495855670528456929106703669558775938055548072187606946289218242325453030322111489820117360013825748441661109821574963570210079401667369571533463772054570650880810262932839564501808861852406506579388928060630990645729665916478228528034394069267286710455733120703700066240510412432495330018752558203404719731422060318295391025456284733352393195540916136827980580710725696969244800440290254164285399697695691963366498265123174231825020753462760539218099764299792938119341503082835396165793770299401288665116188885184904019404633489568652155617302467799338029386657583646909841052166950661530959592062242244318556790877176454716261825596104474456572647813024012114431983912903160424800714408986996720462364031783421307783356635376449462059990749431769147688513054880065950827104264943163996582674499061067682851118571523425599695461619248514974856885962299627287153824971148715728420830092084678566093495713751943971716681412304364204337276928412636497609296479055858354648596075648826548831470075128022569918997151287972351314003955134865632298567015213274045998274714111699577675765627662388545606253102608164675109618287077374310689811224543792487994744786052791623466889651926010493018823834288548909438302867412837948132700229594379800139773941475363680049295230301907493753920249851618898559987751813913983061623155553952611995881429029209005478626762075304131798996868669980835996014719574851948577947875429703332370833862453018133752277103037535403234322952025321514217780292134798048082204514643705070701405709578107541036903270090091465007333090586311094518017009547888378)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [9317956058758073430759218042018397655946250032988809204738,25962752021863400093065536457970691,2416744297419774144188359545860,10214977348062367109206349155419300790779220999,2387032521352242677289356563468,2505892899010933409718121436174,11107039809151731662165289395773253460344673295,6106159718936662225206388968799030236732486082739522212880,308313128414886849001100349,85507882164670880237219316481544617067840527897669,284121477454383237738665048,90988022688263412202109386749451596132104749683825,721436679079452652002616154893581744095666063019840626,11285462128888444831629477683486729040807302262,10036380803091123651572592842969798305165087863,290170534257403017484080250,35421207768704862426243,10437935785429293415726220625175799045946053765,31288920899224704029833,2079954478262417324638456091791,2198807604727427660518250976401,37340209683300512240789,168166327991091004337741175269384492183,28337333681851387843740,2387025266911683102404143879327,1197934844983480790348695737090046016689316,249913038346299138246955980135566415013,718439137972369005112405593837389963721498146845201574,90988736312109763883817223173036132008536626140327,291385954105731089848112298,275663423359081199647298731,227305653569578170133157036,473913974660849086315435181,1822452069906255648387078722735,275660766541468859902039223,305895130102515090966090938,28336486864381804909755,35049271596843900369657933114119357,302264220266753909519619262,265991427082939928335193284,2387020430027470696815352222917,3723878398533872686337485444295,257529536695491077269886153,70157743536561752799670071769978427612632914728138,261208879320134823866245681335146517707,263202721313864186651725922711822374093,261208879320186812842370212121401857230,271842703286414150849476137817389274319,263867335311704655612053295455707206864,70157743558342482738641317344637342271183412925649,8564177684451116837023260648808831327678174418,70157743558350459080270741155284807754938472142035,5068785936013449066229011330067778970818768975982348746557963779642583,28558900526089675608294316799988953,4708206471003681777642783088367554300578089687389143438556,84777354484141797693677254809392290790823343920349,32765309057824266589407,232141207166150953997604067,92815345907727347761351207877050570271137719882981,232139437521728770345243878,90988870116570985776458047103692307649964554294509,3050387023611366506345324647662,70157743449434178879600241383792661750764238148848,222464932326323257011377394,88066134570646242883882918542037376821713115518195,302264220284781517737891060,31879288760580645819638,296219591114641966700991736,85080734143412214383964900943617299706,2525669716493504679048043238652,268409573870074366037431549,31436620943808122164479,1208826539343171935518875293334841816454401,78929652903931938105655095106217019130816321262850,11374588861836709738502961175615417145162962183,93180631956182942501378663586805395592400328168715,1822452069758609631605758137612,70160553757177027910404158602776275871925698008346,1355849125049062731071855222655004316505380,2466234086612545340366073206053,1176142151667820928767489943151653846979879,700479474566755854720197509099925665521876729832641833,156199705740590132847743722048825988394,1355841817297110335689027937258507142403373,259945322245334287285589294,84046380527335989634988668863696018715025231025456,51025776009846810208943539076956910991228336369510313069614387,127619275590237148795103378939045451060,2352196562604142765084704229631098435147063,3763492480381156550302202991928,224884112257237610619802940,10616428876584732497476240906131091747961017661,6179692569058967068217384952953808112017492313025520833859,37635303532075701671238,127620005826315985231159187213546919240,2297829508800906703436299933001,36750166096499361027403,276877220524476501689406796,1285058431381495673447760274688907660727629,308307963849053923833484622,308310325320560923475383631,305891439870876066513065296,3723878399419406473858963510609,4129914263624942810397942781266,2169098254481609867387779126611,1822467788303400159957789873492,10385792149422011059318322646095189,11107099725434735743761587206048593204483954006,10142205125085246017967721440154967,10385851615280202633383372511417688,82219369834097507238671294162372731270397463074139,81121905392587423609219356099582775047987031414108,90988022688258095208996606256010417172840772769117,85080896432375420562882314982115382622,62072690168975332872683776209517813945985328508921756610925921,169496610751403472316191114436695266661,165508034357877938302632221170999203175,85080409535702689151521752243280188778,700479474566755854720116359664144640736112779691005292,38571172372524672155835228597284996255443807643788986153669997,50021635825762927382754551412339773896249926899129345048810865,28336937211150403802483,745380459556296721620975988645010030348996002333824372,20203577850363389209749064449299829,2416720116099134412842527724918,297428516934256595875501431,11374654204029203831276996780743336116033918330,10884026937243897532069148304969246812118619517,2268149173217337386396398949758,11463966107086838174090522031710536336195491199,298637885547795384210625921,44597827607529277319750925263267314845088144185130792230032771,2525669720921750189604904670596,2060145019782139935793348875653,10385831787681637027841511745787272,149555918778703749344625641970375333262,18012661620577288440231805022016911,253902021312841046911718801,290170532924146211954005394,3343408600336822721631998171272694629098943546645281410016115158422955,2357267556681259363555492337068,2268179400643084937144444818861,2179039251643550627919248889262,93181167337425843074177030785570857320654479005108,304677642975694544164263349,36601799132112662205879,28336630966375742608824,5321399273142744910432823152551787740944172754965735642553,3723878398533872721526152500667,20852545594347693079003287133984190,83679533225258701817812860564563662924059015615939,308310325320560923475482052,1388504269221570199784704844090048782177742,232139436260701080787555791,769331915013371655701621622774860171617784571983795677,15578613941682045447980074520974814,745385575927282448340232710285991851855967379934385631,20447016290455841378974566117938657,745384844908751372067308642112635318119233392595408359,86969696132227915960934898051722884017000801867240,418005165990485538427011757199211195240216917887821627168185357802,166173459780896683451999504693614679531,1372176035117922625831564340672682441184749,745385576016485431128278276672085924355262810541561332,2139420334092844190245998302709,147559724025512351499067132704340121079,2297893584083135722607916258809,1208826541371472343602591231437376753702394,167502768866715606147261295601824962043,33797804220431612351996,10884010593718641271395054494761215894623065597,85507436215102455816620974008502552439293600306687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 809076736898641419822711835221160455398518883352083942874952456140543702627285377703786707659947429276545965640573855077832037387472481691927832504053319549515079315642794381686442069532612799876806545059741748068812101509354646162904150835313693854546050635619150770110997533675170298450254193167870443421200535118110206810106709112282891674506885934262505940368623779056736292027325540997775672672809633424404559487163602846686832421049880290220097592589145152492990028048452894995632174252347595646331805811382024649171324499100077906981957866228398294386404516628757588186406208611599328400198657028037204684240337736202184095540629965562658841938701524648249958757553865217686878626235768422039830051600186966717564641436430805864070763434336182022766474759070061121170001682899187184713895087250410538276531685692529702901554945635284213615336328491929916167869521251064341199313032527360833555979054921996329545912712283770120241511154419311229064133711847760083391102335193382089016899364104751523172535432236480460388936794557562196380824600597144524741716497881413878292867752139518210714291593112643576409263608054063173054098147707931391984753954415041975869495387604861171679676757346185986351273191337543140561235583255831596068518946651257087783891081063186313960096640093735346561708996619626009687029841841568186160646829470419556504111610185152196076461096976605805994248941535186722249788395610040297640954246201068813461516498309237833373838339578993370673994176107076950466972409273534346350834759067258412760259130988085162281568282074547545610796378018071513587395116533140611652150159642760005752815999880342181554096025885355864496554187404686252694129589730048657563817464937960396464089793289572183288441006808354836226593646694780017741749730227091995656277769680639587016781882136049595556564847615292987534439926304865275899004416537402966817751150935720249247662501251571081473695527300029348592341308382953537822888791071127772656660245182735818984438674383010528290111974733421698284961559920657192674688693311777702930510184953441507426580708897809517437955333545113162624026539311231088106340052445094317154950907472598116393952674253676714191247937507703089318262750703303262382231732399674236013622489991755309803534716624812833119364377742062653018799154101500926678213801801215757877390467750416668499650337163632250213615341085622432257204749668299724334906225841168299148272159527306054971330351453200578670105039377065629156893027759799782120089007100796835778650313865174147787477451795133682252424646814119991780632077157553071791416619088444860895474164658200610603806673539466358831661136470422822444934861868682137851626826400204914765353483021701106243966500974162380196687402524451207168569898441795578183520057691081151287803676922856305405783366856671948983468737584683228552654759813111216690969533128481929489303112327633807564478116419311045162708375717925853226609732431343460381433051855509001958874374776701900400465930006860442805076012577271905634167994111951275428810217639130368768127359901540288138465409824526590007516350289715626134972000150855338880333662208667725885086576685815684349628443824541207465178998688557742702236869540767000967220422645326388299639404275184354647208597011139168649438060276643412799798011399750057193535993215918133305950338054085666378677634844074088771447248694278903299692924236255575774635372406662604619734969743729104560549263508820978865942312999150792962601360779945464362124101767381225635046147709789775841129556869269813021026944000889416880546090587237583061731064130216109406204232012889946667929241069916404387113586561211311456070782867797356932459017553149)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [685510774797180089230543973078349832948946793964213761,3464767863899232366132008089058262372713014021460821868748502185252364,3464767863899134277423311105393333923418422261633579715220108817634855,28383378341061708000651763479122148137586492004220224135871778934245201538,1901671767873296776226456376963,3356895155688725582685110230860436199463579314455535717136644347500303,51628696469663360230731805713088030007878215723393634805389123,6228732423077003264669471867975212752983269076473646651205,92816460787094926326419222212297690805699014793036,6106198640188817914415011858015474626506591621963222587213,264781025523790604961158991,6228732415038654903920882005597103946213513989443391559505,664550648976141509750482970210519381394897434463410004,34683698350915504445269,745384845176463760289220273286559548174227900523583319,6228732423077003264680105610792055089278294607405833230169,673538885160861842556779220168910409846195892730435434,84776640729607074799743727423318051906689154389867,84776640729607074799743723796540593062801630271340,232141209255836576407852910,6032614904599388991799005446654925539425641826934987659119,49419181298478194620817462588450636099495611510376048254228336,6106174690560416319330731868786456275210321084747309881201,6106198640188550087663999007045918778979828474806124910464,5885465386505172166768772782547156728309901110042342594440,419653080979327205978923794983697993735164482445025806393978623886,88065019413601606365702014670152229857027478493072,50021930163691496891330594433476140709784096227750247027939221,669752802087193458217119880875153786804120,745380459600898212018605231535920097167259613185939354,280497946838704292802860956,28162482009816885343476372783230206611028850962237333033851719682591463344,28383378341062511543332454889490818090501266031123981876459422000533444536,1904769033650171248196401966244654773561849230383506228206878969305613716455593967,15603867967989414233495934099843146710912592731489733363178346109093429475975724701694,1355841817297110335687404263492050512222207]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4228324848236900730677907236558095064450903404732549751736257165125008439251717407787921073891261985828666713249055506991575434160123073519831252664410220599189350339146662780006619295527484072205175990023628716441176898165745735198725156770098115532720481333139969723549957547834775524360077106093161651255920178614329325108453196190160268750542079504311871480132001528563584765207144377827003868527292597970648907179083808274908805171848284589435038280348627625887025152184039290915994321529567099995435674613416552804893874122316529525631186870508786498515689375457838350847788098788814026897302002742500873138098587234936340042961491227840229678378458130102992811453810146358002091314603129886497547238754215601486189100149121544016290878225693438065446252572364364554550986294170020514907684913434883458832888291077690405204224109095483037661291766461890823636674703309752532521522945994887378837340990207830246191855082248668568650097727560929452017830556953706554908008019251060655514475138021964798503177663519777165071673143401963130610044647695744496459239863477064975405156289588367133118044095991843776917434090361434521874955252206203219830107817465433850934001749918546549875345409182350477222907316759605357070443479990135942418529965802415993390413485017034519930517646135557157051758719813444086053608202421376345024872185320861663744219533423282688519758422398060130732098627269719275994334826922396283362524813520392448165462746847905200581273128281998389015147011102071407512938870613115304731833722535268397671869993500514791198428813719411217613322268994911598255158577476230039182967560113236038229502641141540121162929537207385080958739918592606099341250460173627381751453104531598753585896030760768130312641555340658109517002272280467113656436235787874824747871987963261143179147213186319423821362939330479108780172699570032344338545908587122361440336572411658935865396813499033154085088909295407917271809756529807909485129920614274707528723281720893641608284200411031833538803177713222654270696443460348215618948419084591264769024161227204313822555723969728816093834426718740391135182809574534578362654691696798099654567112523650603157216062193312712525922227576813392164398157894890584957882328624219681107993610188514712606481121505256088741627306657196950911555183435344263075344969910182069725626448215802828221501523628945370454012465848319242939876304884196266808953686185227965873573023095178961222245912445866946588857370772211021784539397341951860408555358541003065496461359725810486038896155780243469189503011253441432651805815022327582220769784124700475428655918932492196237542298834339052839217974427807890122507148160759612368466713990229974419190774043799241796456161114393363956243693683949862151145963957527898208955982484390985166083374833830141014225106448473135706453082905003316058398611957438841736993266511138476422054111242060861496174251849486678663932692234)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6106159718936662225206388968799030237027652002317384521778,87700090111740290173060540052429102552394298529844,2139382855178826843498389608504,68698784565354902939272745015579827634050846300387,51227329928153621913145925953958487367686031490962021391505695,6179692565038543991647517562514722571292774392520836356388,90989360912649731334773626121583088645521295513899,225278303888905900653900602970992299291745012808718912166384036121120534337864,6106036987874452052455916079605850172438959238405479438731,5709671412662073835914264859074772463342197218,36159672096968040815076,745384844908767705620920936290562765334291423765961189,422933242207778013321030775676896051215898765219629946393689758182,2525695110135119783458046679527,6302367049616729838846624610371085601785667102295428143593,757356003035927619206151959105892298510346481919498742,305886274782577209818126840,1904765415147423021985295828228667453977990148869144319879525586709252299101215231]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26856057683288626069455687926265013090445585165005504749489841914441415112389268384630050477115645933902143399156308962928163613397411673639697132243635590012460805414198211136541596335669980397901106762583600304731836724664231387434925458817100627235860749425147186893819472701143104826784285105004365425935492553904623695809076599663651282961036007246315386572203499443041471829648490494250719598105235646395312421809830970485149597570470515423905533416657398371100757644120398903063795994022490944909666211871779260053923740308373593350864803355806927152191629712071305117803606557565519877321310786756143168116188744478530329207649842534609440057469370726753535079353612290705260150690497802617784374902899160738420354774312689346241625884519875132258584394195642002656622482941597996250637270308655025558030227710777097875381366274676444445088481311160568196554668353399258208461281791755332924566391055596048167132187169575465441658997467684825271594018114889332218229736123928390416737806170995610535323529035028917149019944472213091694104767723670384242433915179786112851136829878336778533463818348965564469281376239802533418325179029668792698372086925796585949799539358335964163742927523782895187529144931429598447303983013535865705285432039681773772805891031564786825415646613570518235134624765793665860029459104397913858168098275157619971885193937871371835072659240476962010834856317332049512711908664565676246569226640821742020882780081040978229387178528374189891665931328694612066281367285784053132255509956472887253094134987756426156096319915004209164562160916087401349895223355069617854216293385905151908513815192516934683889954791514616662160558850149162611190831230975628223921039767522558378091464909789747327518305567203980075029360992151135871739444977206122860432158825088389546535031876989740699375780019612762969273681617829340497237901684521910573048485712224532023422879093174742378879654094064446685488427505124785972877089411312567852777704609354376751081785185566409665643743241300851712781727865406606556239005562758534523204188134537920653920117562613914919962354659575477421677348826940052744112595328220441437191231293655215238450485735792273694809103859086449449183981268426302844826928979805564458581409654570342544743757046923199026769127241665383440976256514085724865831813840599370974513597374382199787791171951805969259418207651122835742774915899840413232525115724162977218528196952283110512762618343200418637877001309495263605675733129737292037831950287028810759795287961066271967544392872216693149182437489531464766816548017170425665527904821732659637962887643669729275371417116153676168916180417165099223076990994859717699310567749691665660159567068633182187047920827315931935126752686177542763508712095978177877508378421331159307778948119106600495037063235877026712190039000730450275760998815658734339401847355242627413239315881109015267047337307273684341406)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1023691662386278851980721004424172527852036,27452034198080778836542,3424323003969600622361794722288047537116763655178390336003231811607115,6204116703951861193117450109252058333088927190615125105233,1306838495002627783661404677102453683690068,51627593042941652016727389608996099926986480942868615929436761,1904765419122855877683327597801305942816594822252257656076227659473766461929331294,28041933645486076697184,14118260696385844297372518647470689,1045471062529287417778933270796703214050031,304677644092734588457818929,232515309951520492881265575903479729347728860138215045907742544136714858175301,2525627403647438611418224433990,6302367044864530016759418488984528798737041529092167146311,232516966613368817696364566544772376598668343509825218268830570954244130315239,28383378247257100052912272315158287948951739669671173475899070469329296363,422933242207778013321030775676896051215944705286219017840387070956,1241493646080764595533048503130544547863535,15603927260781409925327619441488836964088227495898742496868333414633166925343411837951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 28392082519179547649728405039435535073049380377232688741618747525099157260543595237744001989008006111447569097448825979642392484394289242704699536576772173481938393123087918589732008937775526507105424054093819871985418339123497263267975610022013523728186547663729447632944053965812331849363814373665130927427790226252057756447290459835922464385119093277559829133645579618821399623091770882278078453302917706316780317258141767526525853861701218974212010904385562335225529929614101424243317083462607058458491488763998887836467506825986322328218320153026009197009768651959016621339079269278421382325988130504169879914700432789436517975708314652629255185606553118339599406298961400200411720217921940712376040218280756844202047477195725900882733063548470665083926389361364075558512564521308650371347576797124729831876712201260968872667171083735827239992130628700851566105592486020040457665670005517431780004433003232277657412099246233526056545014640740380169666616338446497505655323594291825264889579645539927582007869877864773711649531316792608583558823194822074313700732523879486315351055583844232289924282393572734497727033478413938714980324329637720666357380890149271799344135267066682786229326882670248650482184137133417237310186635307359389886812521624889035595301431901929477020276624450172518986654737893643163012878221194795517251927331006997654306331837325752504306812103050898965511285509764032897084929894673422438651963596239767435559128203661093767886947079423551832745400815005636457974009491167411687957971790293772342202362104701428421851655106019710876812121399128129052294592940200902178125405539943211748759890969598464156065904026346660998418174246640663829163121601601105297421303488488350430138429425483047134173045397237163605501152602136075024327643518452293817879055377027769801499564214712718059373864303836393519798206698180281203598101420609626900148517940580834172672358758803575004883029347418130696813436009004486835759695551789840095022342522583308050156137048312755711534813275996833062283814333512293139786930348461905030294757016337939709254723771685536565179709568384096976590057096290572066171241121309544882670373303730263837645794745427211574132811091524248574167036365062066726951913396882844592905721940476779494481700212663657713256003282371857092061135127663660068668598775234114741579012149560421458020804427807079619685467900855174297605968085234684527169768404037907094624384643488818684284264724535541427903473480158805259426808666390291587234755628384321213266559410304157948582541071861617703505412772413788304369558660049303933851269783109415390292009480523083751907447894007091096869168227330825498111124283934431498901790352121738675924350922823479603911483965482030340486239048346423949863623629414510124149123961970619533780905087279347737627343520673768751862176699320215738364091660605509117247378893)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10348787244496317411541712676710126362160831982,28383378341061706897225039943852620310888913494800984588527873547673443823,8578361953812973112890059374388463077154938163957780159870869012023478411234664975496737856069119]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1164644375714589562143359506562817756793379713457890114638524587599205501911805341772752983925298688803448323295221272354432887144210932585248785788602033766311372519984526170423175076804406007388849659708364190035178974052298194072244362848108761022234906959448535673879743877265952395414863963771643545402931495030179432398422173064028033579964682640157689795913423338303401966797581576327337885006990064330857074683058437834713729985897070930535405212076612799790713934959924071071810647369673204013157618089028702976173912980106510422064508690313704686375973884551815327669513367067714758521904633748444240628120126904691164918850650411581163153776822304931284806229907232018978483101054020661557285167623666166427395947735736253396341925975861574843022579376297872847009237969097875903276565786238986838538228280763837956465780853129754320173407673413992743251425197464862980645822371538911340900178833223279392711122086172196340627441656889777260756971815926793141416900801354093201713772741257436418066918357657985568105676912074674611129205065878855033920005692036180245799587918977291205209585766468851861793450014463668044533819768903513864702994849870396929118967441446970774358258208867208024668253241375087074619708031286644794105029511067587798483702568672832745648602051141186927613867116634396559324851126649423630692076922335624683005822990295467331625487373146552234797808053194429321262976084705820380741612828491929159427873348181109381539634053788336367555605926295907693490405396158742115933488914333104155196628654484030165970073981602505250085563082247555538737940051464590987672185534327145838793983959879155017478980879412112428763580874559181990013134238482837502016319395467660576085285999309865658831488817606967144998161957446711769031745654900005855611027047820535036809321164379041166159609729200172399136242509451197631531947299000216933256517568231179848767025639042291954300359818293285118506025884504931591911721883466298854300357815107023547414039501712364722970592449949983079000040041738645338238589387948869646880281850066093502144832638641540851083131121038222623466736235917433665641575792570293194419817378637422227860114259893092644779319763028755397400541209989293651637316865273106833486591797221994887333524728223895157923453023925973760224117416662226765834234730334142521673666238139456331399465266827705348962305702441560957252009845943581738518359226480001275894340724661825628589591078096278490566388766597220991311458109425442448690684125837675215977458906554039633001355196189119552036052879310429584275122870899404995317093734484342590194306547987235840005255104000187304394531144409973828709949808232760258342224003707169956189956317026026864410919613059285634887134863252510718141591345155409458663928430994009806039976917972409308447333288866043294947861019626270622416)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [304677643876561806344035852,3343428353622879068451105400725451450926562988868631854501836996812364,28337549957987594641025,93181970294936043341008060450935683013611611102851,15603949495576420581526866070013976355958557508571199473603906058895777257276472467212,2367221851732320216593109098258,275663424205757929592954645,664550648976076174206724965178662720807759335409819463,664550648976212288482802525410918287573717345487265609,308310472894504720279773065,5885480363974977460712438281580643310983418872128715071390,15603949495576421066819070115184062308302068828385010403112367551551150556048245825498,2297893587181972508024955379676,127827554267762041821093588578184043446031375987196896753244520147277334074576210733998066,20447115340175244891023092877500403,156201815111188912621449787167723364340,11374632433270178917257671226858258510762450934,6253330183271274710288653298671480004029166012168423579642,3437798042396589175407586696589361781711902957636525189916352193470463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 859937451585981212659075233307656755301290509241322972640085183780239197703805730623853667732920016580387930463875123020050994684450013612076581291246553478173892291364200952261965276746931871830556439999101907307039963255327518515282671321572961582008917726897284747637944650561916638466025498762693018340455857432766217462392065783669236396629573204944872717293011965907275803194961926300252576721848713578679952052786223813803352345328748542766819566447154163755594142068868782552203495636029580462009022933352504449620379503315975657128533671579837991803848835419998485005591486552911978874988322251813587892120780133502808305498312960137768182837446308956768060353588204337498235149095295348354355399609674219333127492814709424482989780783394608407651813977726254706283450228373096606076186477978895365443465383547281504665560380282998331633497341921825416109986170949975797462475698657569900983344873502493136805418088612265840002831519800190095787193235773670293462770469735985669754624036453929658621452103098415145284735624472317354586863271165448181149574544797657429856695724563738424194424670422145818872747017247329629913776095780033379967376538839293266266471977947313111428070770693259470646390396959356264300799133935165617253958157093727926022156435258418766590263158963901644272191363189785459763291587391701412776612628816551013403253080137849410705445325120650279188401804004341775649521352261291365891658549571512512894134499219862613022705327137272795029908224129984575785748794401584663498423012558652099778506435565592698990047780227383384609133509269541566425843455505940547635076683878308033048635257348384686012507926576689488310028573676650247596495544302090449556706635775514599435969979638314295224352664871442208961044513212956576303952486846123665719127609633240394327822845076743162957479159909917468034003188005089116880809760205987102531016839056944293699416179867556626775073650535037673434055173629154379283702942995180890939538872089348754705763218972278602384736585622652642580500238207789916048026994343025601792996850527508539830166076640565010519635774213466753964793912858621317486604842171530651962252592016317476564237946604425539002804347785373778653044760591364213625643645574691631287084923890391360079302289522353445888456281846509575427639533034348404773516436789222848747018577596675777105792803419639713304595029762010620482311782257322374493964253083068176230356902862126168496896115824293514507835464760355975355462800040899490060021688574983357293331563637399174327089140229431632274293259987780389383632248393598144565036875177749117240998415769650762522627160228973952560786359258141970445185866318035550671360599955496131963806860831747025698552801134361739375936841347640818373500273946111851039703851570463919512446304385511733637140975330498329741659664511190494204105057110105669428359659840736016981424380216440427046505095487992101476807126443062356566723482852525328872522372)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [308303683483742931675684976,18823957992635425298685299568189558,3464767862090151856428632172116747158689009045619022031516288482189508,1838025745847788107637312092670687059865376039613512716724662221336841947345854691,124962361131137555173409829388694233354,1904776270655708140538615213459552463691084032954364019828909363468755050020741424,1422968998663412498035142982480129039998435750390395176664854353535657798174712123,1904754563172778113095410678255212557987416842482179288829067365958110919523737931,419652076741192116814847674025762849521057902972889325300862099794,315962589128784831611556962439902290669274466302377434145334960477,88066000847856778034328895225244764851693537698143,15603949495571119932489452837426394234937048797913496514487696014849428641528340029853,21203890422931499749945744610714547189720162867690886862153435569996374445,45802933060988441490126307509385979901596448412724043844067769,575677836621040151822415882966305048897711518968820551872821856413585884832475759532043759126126114808271,291384920277302867188097490,1241498963154491972139122379320227454689750,1388494966329490459840257650566849997021655,1901700784454403135269496398297,8578361954807923098051414773458579769082755706298228691049846026094130865718301589388322976211438,69726360738532634379585592526111353231668165464669369590523890790218638573202171027797917104965493247]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 556407793831650708023755172736158189190931265152280068618747613165010701179037593055875166528526926106899622948717869041034668067354026013781104971804433445647971262306393923895633397667528283060120317682542084110238339915848081177245177650368790012564123371838993297205992801702163243158755469614529153884470536663102808449696057540858388111381534281743388121035544611859641908156266103358400947590501008480513652862382488072185088905686942546789244960642127789448521423090018331163021293177864820628268549362757339991695045203173900064324577789431195507399524584913890406440533247740394243008563619488870207572781109093644241392300140594004246936007527393516186136044050025369314021317256617210512030488120935766485318329045220615749392935360079783662801909117526853119132356561762965538238286626815776211833489075464751304204392919006600860794364267007603279120586535833545190779840963225158806272365491009676756762614954449196540737834139127643786100997251812156949196772656542838196825184291419085011969343658105009907294593342916502304983291657002824456411579515301601272436745881168506006804354963389265124127203777226051651677455917372595846919429454612707456203374677601216690174841515782453482637038279680420627145477069973336804300785515419659437020503595785157834980894996844700357538863278769883228412380451939891426254963781303729789006799907564369344560678527964654943471912435236211523887408500263532046773841853263238942871163182042591675666226586270399126968425864681274757635174709908962360138566202819724196284301711431413799967489409610707315114795756704555481718174131780913685557888253901472289854332596280680914892319557314785401822688916677901970574567337535572153012102301583169970119803878596418629417368610615871963584639379229324969027840449965865085252178376515705825842155125883092872992265018257021002491601674684224981001584278025049940368334631249540782399464202058933865108264746862875312898142649413620502732565680640565374707566760044293870522362522673056078583672857206767607956081073666545640225097065326100157081052135713766298506779664883664061114948745830348767165697999375337480205271437641149491070397417340336220792300738687518627385570528544830379336006036409760990607550955666681592145129216267687719158390335784546617405903180828116960541771128470725139991796867118717627429829056379578427831683203191933530055727739569286866756171066306613898374223650181987218056006860172018436637038980594739979481348294055095990939399715609973057058525971570271517946637270179199544855644810502445842723552026456821016955153881565885968353384040911362956785771915960121599562401499825713484161033169985817703788525305409994963969249984022445831166698987745124502614376647363549731754426497641645659735452650361736080444836559366717692211377249837628509809704807204023480289343031190441389726721952099583158076053581804611911880278733)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [302263925118853128750179319,422933242207778013321030775693511482312655668570991374259801302012,276877220794718876200477693,20284846164661863190820631143326718,295009337021345648611599359]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 40756565900754006108020463372060075821203041052597675326363991683893948312447270143996917923417626964015491802821825427470788051391518915233313957954952664062616880885462460002954206434873880338240707341714109439328520467637361264967370479101509704605915892453927546371532831447709815458117637861931358088144116824453703007104220499213309400080311998064941193345887004900464519569130698519969170555476326185260259965654626631997694332042974252035598513510571137257773266170523151054043474817938072330908468132981864547076143215972697121169533849545585789492937926390036468688228755862800808045043975810947735985219133971887379652730345161819974400366355572787561100307363466804180873519037950819545969622886345228655545488521073198014365116846764283126141527726478600001388921862289994368058921115739271363652999979366955845469576384719152376153957913198672282394851427845876559920833827607183017493775078682779691012299123752073890846792939537128713775399802169665772094407927536778930281946603418095720356613940712141436742315092618456233876195202322724216297742300463689648365609986425015089111565137617476098731555012550029486388441395693654506576209967727699949467393137541331532082389841391563610228612590622723405968914971890209758908825490175069577264317591057118078564977114062047387836323660161956725617008166291406477558419263906272856348214459092853223246175645723202985637766368740221846299815035720924055533310980904286081262409209750030324517863971492379676062493387028025762807220028768578303933663940917233313311824498094064031873713147508465049885477303076710853702050710582054448887295305576425782347261288049809826112537790752248087651925951970492738399710800887426011257425670271055985618892940329541410719020956012957471023545597060312642535013193306165274539929921716053777671868105502680975960791614372916320639787811590342173890202658636538272178915842358651166821428241052076088611474082407240485319793004066462695835816682297565392585091551757622371309238911438311219190143591333678941058470948601724848949875311718632839693290190284573364135652884748360633219068504910483997252935547917046065485438447517998292393981419642639029338391993505023269887884659254499633264928172726134792904791280302921615817731213503820947338794263458337992659834254737697385836985368243703832398018045969753569079776197025753629647040618607932492962836157913362553067972877560371764900318685193710117022541630574245772199962155514438502198620086331903832914020874405821216275674678889358623275347383588726880110797483065029021535471049597311453996597147509810871216045323628802535977255497829937521028204243095496631073197089495422819686969194042078919036017905071372202504596299274799221075930933488709217444491403076290966778220370802766904366257927011914129484624008978908317490218710228702946354996508516111400608654501518460456202964290471489885811803965)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [268413854487542957937075200,30107680711777067639815,31885849526383645491485068522300428,33183923741017352398617692604605453,1045431845434930210006283222511468706669598,31804719887974794752470205656179743,32129238441633811847130110513357856,1045431845759488382581670359921938198045729,1137469192024676078080952267747729380555364237731570727,8564177677801082130307536909870600751123932202,256320610245211948479915051,18661936430520293770854516402136116,1901671767873296930160231818300,377257298287876568737790500841280790128274309461872175374435447759323873977406,301056327482821820817908810,2317687329479453235871921972400,20528116209849975863179353798714547,232136190894769596292408501,152213888081580818251423134505588466882,37192094951266923750610,11285336880384265956639167080274798432457827554,28382569432400834438151242664715325043189490669228363892083829750274761962,3464767863496222645155248663215963987459275381568035242646927867913466,2198811231504868485607339894015,17282514654080720117856479429240066,20203587762342640869806091349501188,18905493740668305396589068881208581,20852822964244296376508970744653063,20852783321148819573589073779729672,167502525418376822147102688461461038345,156202870093626555294647481277437682955,1285058432436388985455628584320102345450764,82218031620602217364764012227777420549125394113805,10884021492725377561851825774367692341523490062,19229992473987919541526905594029327,1047157852791671382346976513474928270855900163726398423153932583644732894700079077039141037328,1263280360304411805592654708673983626847505,285340734711847585269064978,232516635032899183335211483787271256362576469078978394806795394554273536943391,2003710194002016743724296324674700803745057,4169529558383587914401835099427,232141208409157646096770340,1252391325130849243663040853773916393153831,28382569432400834438145245758077334633698463436566396248303739303101736249,127827371697863822304190314706718315656841788073165414815525914881125776003184159162508652,299841939751417763606537581,28383391819379894164358534024280834196923062409809334171310278400084813226,284125314881602108250826155,232516745029473357787035239998482036556756829062280318386262633946117502674431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12547493860735017331159982090462777906225480523488970499545952375544962659350586665330664047697411616783290046723383318365065139913728278851631578181690404690387526560910245313227059788337537303207438542982636044112541193814137270833013615083673402359488120868977397589997960126020588571922279795808955387690442355836420550253888404206715332965278903611683027470473253454740413652606332488019434772062650488585966541416178380494693264968525009623537740041564253154868781983016890309532243770087989604470231643340847136797805853843797380785101931574776898208009501518886188622989378422504594471827781134419879203804785936894724593956480975427347434787703397123438831939038564657356358426391473646845952532119017816925116080774312443210219386001907328481673228322168086545701100138537398383080069369000140170850263381518140115531031031747736869729965406826160350054723899633419195059358291290815343008634382952773182802752711577633142709335597731786059496184237246707742485566904469017390884523642371277285086908383678959370794533563971466385327945084479911697647852265151724824386282751155913380693198552131983091746922699592887084573771870882117774907039606547871341416234909150607206125663256241060894599435434232876349360133151706718255492025221931912626253063191781817094220142870745823950002279672738185096111682605106231233946527750608976523249850211941491479822460435013001492857248394556740066524311717479244882441656430099335508394615034148383150746897891924259323851298805152155245156355450921662205086503265296860916902817952675208544432359869090191127923550074195726352967659155007727661925237598781991763890746460714019191897569662118797239469468980954992206787403434440054635220768029418844291186573711908194803331500210648348802976169419158746324995295931556822911259142586855205397281102189411217374520008697785064841791607749544351129797203471699678912134310136515881355392159981780869718011897354432446122998394021563087893107530523824115685695423657261592820280983828197470591974255851765497481090602224530589363818109738369898685364324489912374950037554323576991691438831260447960692781391134438719822283304444424919016385613943167653861395505416412799843955404122797949244017172274093199932467353045160839025521118332838212397331489689652228621565478536972071168044384715043402255643412004703325798099473430641915605184005973443560991030327879100362845045690432097617641629442105425445387357750263236711957753507709418849088809810192730437214853720079985343385295919490747712066041557020902404801923222948940434521080028905700163796287649313359240155953282938171332906378443479532697552083133871733158366221084842478872037091047534501424915193916190801231922568949480454341694751874467017272289258465146986361257403715087438425970088404962371220600824883960635262375934456008612276014417357739682263520962543766073506330496551577005624510049130574550416602564901632676828082102341430455074256728022496269134002704134308394216337967499461335235075138430959562225611278503904654614518849892785489634113727873700858552935587909618537013130957011216317417741213632585443016906156973577891662738086405867897677083452681117646477188296537771778918524058101453084559952668321534714)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302196416374713380946836096114126897154391859254749570953]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 394 s11 9728 (Replay.Compact.unpack 394 9728 37463767475858376817623463240560498373899673110383197018656624224543762715394350759802473959752850200725139011325665302977913349171636048598085138440136229587676788166357830793306804242299617672660174395641275652671150870812557442542582421560388976522396099161066842496220977551792028035614307289928504987519923308036518579598393004267537632975937807573990201153597160196129553247658278338536900826580314937202451416549815331542666490366655042711502567723341185358351885946360078880878997730350581254753346242305216551803184042904966154843225786754553727224428247554158232329064882886375848928158360095056169288832013662164321454206049544705858543177826544845568892467996186181447317084927085097041836063192541708054099085871061436160505664947575239564760794006194220282737590975784452681962669444197155415371733821937745141294529715698645802532036998634025522910574109537107404531624734887283274883769322545322837199631662125043177104667413477128993129127822603018784230608395622420324855057445897291059159128677691754521799094756079049901924864297842955625872038271692465085166562224546134163716405432724972168765632055965512853802001197513741386177006361224125688729047095840006583441075103340767713149228165142970196382701132836049993626996722270313039787679014601285532790960107939987019645163409673384560379225279580264050144848819320769159495075523007011933512749616521240322323994120991838627253131987372032012996780382277240497178547363451619104433871692884814174578970076269657399534180953313251224091290256475179882313950178899965904366448416285989477782401474956421732362441443652862110931519573290285548502626172875269028108590833019329492239660365430431526710410129951906164257309628102848432192421894698872913061373272304373977668566929182657273169257472374074181982049889955508707875344094836761815359754763864219723200905033908216093897144507788084478086921835961758552861944926033166858607988352423432941184056827252052145938789799279831293317462460130019339812442605267616837391801076982189420122467883856456308092654455532730024903523326001729154814836350301513012826861157372412652985873859496)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426734978938351933266631025068048690966390078560236732416 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10121
  rw [show get s12 10121 = 231584178474632390853426734978938351933266631025068048690966390078560236732416 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 25 = false := by
    have eq : assign z 25 = true ↔ Seen z 24 0 := cell (x:=24) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426734978938351933266631025068048690966390078560236732416 : Nat).testBit i → i=40 ∨ i=45 ∨ i=50 ∨ i=53 ∨ i=55 ∨ i=63 ∨ i=127 ∨ i=128 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426734978938351933266631025068048690966390078560236732416 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426734978938351933266631025068048690966390078560236732416 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426734978938351933266631025068048690966390078560236732416 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=50 ∨ i.val=53 ∨ i.val=55 ∨ i.val=63 ∨ i.val=127 ∨ i.val=128 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
