import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 92918464454789)) (.fork (leaf 110512261177481) (leaf 7379382255801213173892))) (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 1187857))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44531361882121) (.fork (leaf 44533509398541) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 114908697043081) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 117110136283283)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 30238650343447))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 118208171532435) (leaf 7896026202252887867526))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))))) (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (.fork (leaf 1302559) (leaf 105014032031895)) (.fork (leaf 122606218076303) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 8265006124671624773784) (.fork (leaf 8265006124671490523280) (leaf 1335331))) (.fork (.fork (leaf 23641983311875) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528357404677))) (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414891845003001860)) (.fork (leaf 99517145063587) (leaf 125905424130211))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499043) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 1368103) (leaf 96218610196643)) (.fork (leaf 127004935774371) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)) (.fork (leaf 92919941079177) (leaf 101716168335497))) (.fork (.fork (leaf 128105521160359) (leaf 101716168319113)) (.fork (leaf 128105521225897) (leaf 128105521160329)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 58826892337187)) (.fork (leaf 96218878664867) (leaf 102816082665643))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129204227498147))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926672416781) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292645) (leaf 130303739125925)) (.fork (leaf 103915728511141) (leaf 130304812916909)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 97318524510351))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403519221931) (.fork (leaf 105015240155303) (leaf 131404458762415))) (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 131403384971407)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 35737416622097))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62126769446929))) (.fork (.fork (leaf 91882494582086001678942224) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878470707) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 1482805) (leaf 101716973740181)))) (.fork (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 103916265447589) (leaf 103916265447573))) (.fork (.fork (leaf 101716973625493) (leaf 103915996881045)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 93696104703966975552176150)) (.fork (leaf 9150449853405433495704) (leaf 1531963)))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 68723570860077)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (leaf 1564735))))) (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 34638576148511) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 9371810785588751548590))) (.fork (.fork (leaf 9371810785588483047582) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5839069255))))) (.fork (.fork (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688525) (leaf 114912724082885))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (leaf 63228026200147))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530437)) (.fork (leaf 121510330785989) (leaf 117112149942421))))) (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 134704470204565) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 123709622493385)) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 138003542139083)) (.fork (leaf 121510733373595) (leaf 120410684874907)))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 68725987057693))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (leaf 1826911))))) (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 105785658223678075989245982)) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 1843297)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 141302345474265) (leaf 141302345474257))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345474209) (.fork (leaf 141302345441489) (leaf 141302345441441))) (.fork (.fork (leaf 8302034753247350751392) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 130307766132963) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 130307766132933) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 135805189808295))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (leaf 132506789159081))))) (.fork (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 68726792478765))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856913489)) (.fork (leaf 62129722695729) (leaf 62129722499121))) (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419363561))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419347121) (leaf 141303419314353)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 2056315))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 140204713140467)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (leaf 141304224768221)))) (.fork (.fork (.fork (leaf 141304224768189) (leaf 141304224653533)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 141304358985951)) (.fork (leaf 141304358985919) (leaf 141304358953199))))) (.fork (.fork (.fork (.fork (leaf 141304358953183) (leaf 141304358953151)) (.fork (leaf 141304358887615) (leaf 141304358756543))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304358904033))) (.fork (.fork (leaf 141304224686305) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770504547611443392)))) (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3227913) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3424531) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326235) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3178789) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3211569)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))) (.fork (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3260741)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3490135)))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (.fork (leaf 3539301) (leaf 3309929)) (.fork (leaf 3359083) (leaf 3539307))) (.fork (.fork (leaf 3309933) (leaf 3285391)) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3383707))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1105999))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))))) (.fork (.fork (.fork (.fork (leaf 102264245534736) (leaf 13892714512)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416)))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 92369580261406) (leaf 94568603549726)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 100066832859176)) (.fork (leaf 102265856147496) (leaf 13892911144)))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 95669054717996) (leaf 100067101294636))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102266124582956) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276)))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (leaf 102266258800686))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266795671606))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646)))) (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),⟨(m.upC 7 0 [5, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [23, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.upC 55 0 [53, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 58, 46] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 8 2 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 3 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),(m.bitC 52 5 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,151735020720143,151742536912912,327691245096977,433244361363474,327692318838803,433245435105300,362878838411285,433247582588950,59379265671193,332092513292314,340888606314523,464033908625436,340889143185437,94567933251614,376077273894943,376077810765856,499224186818593,23356280866,19596021795,27651706916,23354118181,27649085478,55572729896,57720213545,62015180842,53959954475,57720410156,62015377453,62015639598,57718050863,62013018160,230919187501106,178140479787059,230921334984756,459649822396469,477242008440886,512426380529719,442056560644152,477244156055609,512428528144442,459649820430395,512430675628092,477242006474813,28725579838,398961164933269543421546560,55572860993,58794086466,63089053763,55033827396,63089119301,63089512518,63086891079,34536232497912903700553,239715280654410,178141553659979,204529832726604,459650896138317,486040249208910,486039175204943,521223547293776,450852653797457,521227842523218,486039173369939,521223545458772,21745864790,25503961176,29798928474,56109797468,59867893854,64162861152,55570829410,32174977212080062009443,208931102888036,477245766996069,490440443531366,543217001664615,477245765029992,543216462696553,208932176760938,490441517404267,486042933760108,552014168559725,486042931925102,481642737930351,34536448719079703908464,244119770468465,525629111111794,543221297156211,525628574109812,543222907768949,543220758188150,525630184984695,521231601340536,552018464051321,521231599505530,525629647851643,525629646016636,516831405510781,31947657342,33021399167,31410196608,31409672321,31408623746,33021464707,31947067524,31946543237,31945494662,33020809351,33020285064,33019236489,26577834122,66311590027,67385331852,65774129293,65773605006,65772556431,67385397392,66311000209,66310475922,66309427347,67384742036,67384217749,67383169174,60941766807,60940718232,56645750937,302267762492004626020765850,274910391472283,266113224183964,266113223659677,274909317206174,274909316681887,257312835670176,556418657849505,556418657325218,556418656276643,538822176313508,538822175264933,538817880297638,266113761120423,266113760596136,266113759547561,560817241297066,560817240772779,274910928015532,274910927491245,274910926442670,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017925607606,552013630640311,4107749085576597689,30507002302834934255472677865918650,25962752060549764190503218990452924,3723878398533908715133967536318,290175846595386507745562816,290175846307156131593326786,33945864616760112255173,35421892403824187412680,19797969280835569266145417537786059,2416744297419774144179768430796,295012731564574974149791950,2525699939344351588941450088656,27451673835331179581651,311907879299243541086212309,23909610725211147210966,2416152792,4026765530,6174249179,10469216476,36780085470,38390698208,40538181858,44833149156,3490025702,7248122088,11543089386,37853958380,38390829294,41612054768,45907022066,129757137703155,411265941475572,398071264547061,398071264022774,411265404080375,391706724319651455163306232,31289353326164871090425,33650536567599693697274,394124871286943072905269499,33945864629959086248188,191337842970877,200133935993086,186939257491711,472847183614208,481643276636417,468448598135042,481643813507331,472846644646148,481642737668357,508035851194630,516831944216839,503637265715464,508035312226569,516831405248778,2525699939344351588937154498827,2357267556681259372349974155532,111413072141,220047817025446134748254478,26714110299565811962131,2476177510334501902959958921497,220047817025446136090661171,37635807919851809476925,93181881081063554290827707446968378520659747344712,305892768649057683332469066,257527913381994995692802498,276870726549865660946780614,6302379016025378014602498758679654559058090727250710139389,111411237374,114094936575]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 44898058696893227162524933938562060589944164855952061970670832120692694398379077348574210328868321883441809338741987509248960246887980696691945774356405452898966228493592360855470676635535775516719453483279041894377101643143587761218115047103526846381145103392807222668239136867752644364664219497530487450857698866665554310114330093185153988928012755164308931197811710089184474958095334022793945718178664838745563115298900783163766896700484928664116541222937499165425326023551885527535525467264595207706411086267911875850983592028208722075519494134890034563354279196238868280648695935384790335816695837120030939716687678302155770181128554708815625132903074615546430831430605162087712039731576152124115007135996467951428126373680492088916038700900126891996652405703161439546816123443377613376859309346911052571862732465499145665083697267848937801277781074735847923527601327344536812771437805041387541410736225271256409829728412827472900237062576783078055194800628574271003230176254852242267374326459749036156183663060254170770701013438357139619918512933104045046205389645632456036888860283853500514442156227708930056528022501797898095063247315574554441480060218258903953440325570680180214666044803085439033466019614088661264437805209558725550632593642236655184284619984199769364694283506106214045769631798073027647623264564968345569258826185299593558916952019567024667556371992861977943509457598747442126478699936806050705467972678106466645281792366528022380525473557413139032337309536228392593495658030210054074798644006218422898573116996663974661935550027790135738805619653579517224303590113848000373291487972702428075778576718567613617059714399677556597516357361913773072596180823534334789832808921064987496007592728106054975919385400021248084638857965204124683726678096957879396445612351740496961022632913876694157549561595614869904458507491434431866955743342534792953446474144243197996948288727786000105544558634702822251510699626208734181828385868293702968722953847001608001882136033773784563306515535966641676459109030894923266055893456007955587657734700011315703298755700531175501867406483098834951256587124396906962525596014020923855494249357266966714416055615600625618681105366510067294480226444474217293177584694774620404496912399903868587791729484640358999270868241790265387557004943262029452763047481192037220253529921417150994715961300495245379906094866117338641942357256713073938240227874779107102620191418037653690495278163363860328883031539324073798914909694637164175883604908796076761025506576559916803356247272557396922886273800745581638229516111301980932319684528095745461769810876060698681478457643156635272761779527946652252525843025786445471927663460727620612870198215659979065442192796028376388310846552404615741101437005802265088174399797987010333313150825154310039887156434526700795054112867726919574091399262420263221471761190820701903780650588052267598252439153542198225767330614071189427306524950376667885729198351678089622934531085414146628775461131798976218224203122273771887904488725272593689675874606276760390540211233638026714692813280407147199437694109959771070292182686447695425787010843345694546189918367413433420712770334407195165238360478357077218229445499094694921643749403279395870455646057946501131088041064929511393661501723974990602548552557621944516128268948245716184081271626289592965021672481588889267795881448099118835503455554893876634504205359237411948314023635250847174292919955188077155079446773070232458500643087169466408474595885577596983511749690073465271850763162326982089470830178385174055363250952593017056956648604825663399562494433800659562991704807161426640351834536264030050340882396138994375090695588460719705356762639058839209177982458918977566981507858219834865647965582235731875659515388195480685507358818875354274659827714)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974723800339790458176694391296,473913975381508598435877377,2476177510334555939557612818946,494455678061052546466845188,2525699944067294602927847313925,295012731600610359648588295,2060145022143449308805405741576,2476152119350389026202514690569,2476152119350389026210031047178,116241895947,116243075596,2416744296976998214624686019086,291385511383846930658562576,20852832866560408377498278493196817,31288614639056880046611,291386101679666085457367573,102286266902,113023685143,110874038808,26123706470962144219675,102284431900,1862087914042038434918423728670,478750269027835068952154655,3723878398533872666537954611744,3819501137640591906,101211738660,2198811231504886504404969624102,162185370026511246986551563982979011111,113022505512,27747218134252147839530,470287788290532664729211436,470277161668759962972721710,67797605706495997883648211980384342578,3763492480381354750471275680307,111948763700,102286004790,37192671763905632932408,111950074425,2416724951802412891149093212730,284125610047548079492993596,2357267556681259363553881133629,101211345470,1733320387077744279796490441280,34536232493505190302274,302266581756288516842918467,37192671561571062813253,101212262982,308312391481982579375968841,30550546517581829673546,23041728506159402222755218484400715,111946928716,86177124941,115170382414,94768239183,3367340786149004507199608328784,285332469561573088397005393,479948568225676996370371155,101210690134,479958604479581744309408344,70457359891139638563532955323616924251,115168023132,4139826251733796487500073275997,3733781910583005487027845075550,3733781919438559667073520112224,30506011840789780536677421982454369,101209510498,114097164899,115168154212,37635771961429442105958,4594210436187886184,2545513032866859723422497837674,195868859424670205243167339,27585315141253940271372237661835885,101209379438,276871759909884336914338417,3723878398533908688737902826100,30830530399284500837764638585557621,28558900523671824005096054492926582,3773352469772257303688145932920,30506011840789780536677421982454393,3367345621852282965716307153530,2337458098053444064108645585531,272041074794409189417456252,3763492480381408725488492253825,31289353326164871647874,30507002302834934255441878655406729,213351479155282403686396023352931914387,22717170333585490824875045145940628,22717170344465971189690463112794773,3763492480381300654491941311127,14318477796134922361273411772461864289844368036,14273604068550267865996083202444000091956056747,2050257218750498952773965157037,30506011840789780536712618435154651,422945294856114162790110290802327371582777966993889011682698498954,111947453323,3464767855461287221577680386793131652469097914096749972123736544809913,232516634803739637066214632377271560187811031835147249499473930537382487954369,3464767855461287221577680386744128331229360070488689308751884861739989,7871660441663118287522511409389212411402340980056885335016,1414226732470408264597164309235524348041332767141266259211366228895293617561106841768383312666143853364928294065122628585444422226943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4668486401304792590692516970369764323870697526634750515051783931418084612219007103739247432203126028569018974706310120102395869181566837734376161431728849067335339042588925113893779547179968981847369239034125515961406340105096465600319900377709064621520248323104024687874270263847199007740290402330876411785806427960048755956773884816080011315610818101291488523631849031686629751812283428040759918878865420236423764841696527156361621622729407699791142628350726394864001728232315673768214774263769792674678264696558936596406694207718631292212990128651197941684011675686404589892768984906765889729392284651125853128606011558298119458941781366886527567313571714121092554353210091984322490796637087978372472354761896161472780993072471162306728770001931094087481972754414807906082026296834666279277304150018543584620191965623293005560027816136418917938759698200679655250746756935473356585764369906387497523604651887836730420940277412076042698565878377578538154312119398425044085124519989905014299108906068587450011895023227789606171978914333729575576182354926707529468312341444299852772700917320591390687050838272939724162061380813626760569139950878708741170038751634876819488191029866329922266924655134980880241243063254523773307428618620789958475991856014816782561543286374773035285974835142397378773505953437677615684641171346464685843163688593094798880841744146314429003953511236784362322247435995109519393457933713723864276634309856451281940131440993577030992488218462051417290743206062731513996922410369901242883590105079918475030895097990143999649924740114111200974951107010472975557751648818771965403073582397123457084959714623551350768050310826547946235735055449250201496242416695342780062220532140193186381986411131387393851103047032624368972860452008548624421758846027093977037706557627869603877556417471398096124338299325840435123812520796348427449586541539462328837137248842333690264055299004589159863477392256275610769210306788385648051005847845046471002921449709933239114795190676028941847738194319221023730376653728159144007115578726476473347814426877955889855455482177389003484898395465609008730134686923531900994240618510336817820391482746965737934258763979921126617821301014821163912596331597534551120271631150663648805917290311990467869608706555149557051397815367799081706281285465906521281536114146845853045386935977673169397083641852489972686201484952636781759436111084471481335053292460314732461643043952019979763394171789554826844258585482941106507755025352102376677416642716621656005352762765259633696333034501380369939441769267896568342672842601421656510845164866983731166953440010489199011057167409920816045168503053276630096729816404761717100978018062426161192208992265124043564782044646310849314644012187843130242302447462969889051264406762548647421756524261364205922113718742714350805567846507913988108372133738385498016400420807264751354500201015707598306827493177743517849752612946223503416898911590024975539024401498230519185319687221328956903083566947823771670635410376156867177590577131387218252443370050588333073832249094472685045807269451455996011924369469691453577220543160002046813076439499179544062234875520270694069522652850597240087777126)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [257527470516024240295744584,3179141250915274771736566305865,3723878398533818651929728488524,114094019661,113020539982,3179184781248251330974113829968,302259497341767517918794833,241814238730091270764696658,305892030166741407243736148,30506011840789780320504639868671061,249922448552422044946299815446302037081,4169536812676645655884194387035,37339633152170875229277,19148902413385763214680613261284497,116241765522,23041728506159402222755220095014035,305893801864919384413312149,34831632655246777521303,162185288738393533331874391573643826330,111949288603,276877368242553078756578463,3723874771756071478709736740002,285340734711801393967174844,489630011036498777707058369,3723878399124258614864468776132,2377056458551455663814051927240,32470161148251430589642,454574999821002989960434892,37192743583977506772175,37192743713720954688722,696981374102783361978372380764608531010772,4169536812676645614097652258005,23909826915584906826967,37487062855415949399258,127827250666461176463105098248464856281995038715058752102478579478163560692585899420980450,29856974733472189105270564448539875,30507002266568192810809319411684581,33649779844097590301927,35420667275173707650281,26861378024972473799915,20284846164662158320711406885868782,23909718829193849738480,166172485690399667443894345174160053491,307094018911444297101317364,220050178208687569570338037,34684040540910610683127,33059484033738884519161,4540129834176255232,23909772878986988360961,32321614270791040505091,37191986873674107360517,3763492480381300700669818606854,5709671415985387253901048637725684617167279368,37191554706249824998666,37486702611429177890060,470287197922664710911759630,459410703171527897864082704,304684728561435151883965715,33060384698677232178453,249915471938316952503988834160990754070,270826834600862953365214489,28383216564925454148428238408784830886921474658042550528213300581724230939,8578361953813458839402287753810841019557713176370673830046431184669210090267325659680337721988380,3464772800010090798134890780454486632740361671204783293407886056527133,3464731655767538335415502019614329068070441367404055104557281895683358,28383216540237863469727642328264221882641588728542294980161477595173393695,28383230035024755651224379158772699831366566714273847103464653757015299360,28383000835980953470409868978855026879321939760542601785256470949275800865,28383230035021742102923031247770016401049997505793190445198270923214329124,3763492480381408751883483223334,85080409446555291025279223808734008615,30108185147923100734760,32173968282603196323113,32174472685761461818666,27451601799733551109419,34535655966782998517036,33945288098829181195565,34535439789602838222126,34535655966783267247407,34535655962384952005936,31584104809011551474993,30107896891158669956402,33945288085635041662259,31436639013189729228084,28383391824320626171287975634285699903712989510073819311110329294159516981,285340291935891636538873143,406215605132538870822868280,340930363831959589640279353,319167042423459685991585082,423142632912737698654917947,423142632894712303955416380,285340291935918021595534653,308303831273901293110203710,272040779628476411782599999,406213243949297436000261440,1238086331854510674207962862913,232515420433442825162587958280049487179564553363779177732032752245860872394061,30506011840789485046408510727558478,35049271596843900279592537636476239,493256788495342665231177040,493257378863210619048629585,4278468280955347790035913348434,4090296556919147956344774661460,4090301394983969988251246466390,4248752881947676631531862562136,4169481191609535217681524430170,475123491568991181428036956,106577565021,484794898125908214825686367,489630601404366731524511073,109799380322,3464738238589334722083781194148977273155107388233100361306743971419491,3464738238589334722083781194148975278907465518786257597117208525182308,3464738238589334722083781194148975277771650580981764053376162453165413,3464738238589334722083781194187089562864250388598934769242632151274854,3464738238589334722083781194148975278420687688298617506942474494317927,3464738238589334722083781194148975278582946965127830870334052504606056,3464738238589334722083781194230645705830130511922246718993898482341225,3464738238589334722083781194148975277933909857810977416767740463453546,3464738238589334722083781194148975277203693526777804693865042702931307,28383135650523830043310335542557630246998632951987116446909158968408315244,28383135650523830043310335543271254093351612892516259431633919733423576429,28383135666981688052368924963273961814659313930076445608097675167436543342,3464771151894700549645276841596026258094501139083834656819264185341296,28383135650523830043310335542468405482816115536219648426228461647828620657,28383135650523830043322308530371888615562695753568579457054823895134016882,28383135660399669823084100794654085084429911910140666442284897197343282547,28383216556694716848215545217249037968895437871420635533451973208455419252,28383378316374719752054313219339560086679479724008612052112518090268251509,28383135650523830043310335543182051112557490399950116558543321889353143670,3464738238589334722083781194148975277203693526777804693834253424399735,30255578934535570724216,34682797512225863112057,422933242207781008303127244346555764753583517565697513900483712380,32470161148247404025214,232516414406251336564753588178519682564240602530519052634793617670706197075330,9817716331555491812103613364082053,2505892906980683546669371757958,2505892906980683557664488035719,2505885652097600298778958632328,295011403236843491831715219,19797969280834683930489893802907029,35420883269812655396248,1306833841325191054290886445948966844765597,4169536812676645587701587547550,279819694398664145425769331780353824159,307094610216195113294468513,272040779628483008852366767,1306842482524108239716125168009110086751681,1047162329793350200102154848280015828917849157858024685499228287455586896355969378849855018439,232514647410873937201123721442208053226692590909119236626681499289116275021256,28382569432401035428015397409525767411944227241324450798773181320260392396,20528027078161834563482740957779408,24795342688717003560402,15603942083074342069602452325558871251467956228439438297156593891300904880395583919580,760353910455204331694380120321651663477334872767600100,170825595388028443832807280296320996841,232514647168191627649961362785050862365592359956728465231808484083410710468079,3464731655767538335415502019674221424564851598268275113603595754182128,2228556856904981247975163074034,1372168059425439263785085777843312902673907,167500983806671164854429396569808573941,2416750342639167902335458448887,15603942083074341921261859978912341619379924555257617844055697393256183422256984004094,2416697142818690463010056738303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1584195925282423690844858176318757185414566217769931763577527530393824582107887758879951119518463270400436422062094222168776274325027377467452446147666173061922402340706791045439820070883646365099194834128198161654479874465211413761562274253111549984996348636456189428395927465189622043431207886841674082057502942960556000118745756962884271933997582977857622629786996190487594244179747078829965843414145170519302666864094046740495152988790460504189963866344768752118910611785519535968272219312616980083063321848637293954514932371779997908680358746161849589389421477198623060181809896143803808176620252572995510730401493810845826924701255873536209702474620487338566897401072247352994770653821909054888759157336559468256523410389608302232356278540289088850896191906333292535356266734151489308226289413317355174816377407515152199248871613384804675954208817784153129643109639963599736044963361267936872396646746579007052940389034167517266856924324065176039795940245581891680748503755574342718101942198166950610076886015178511687575270991284814810394189602403442836143867008412027455796244935517421342451744963967619708384683070502325376505805250351687049277649422937790013328069011037236521589201560799608127802435410102229827614740744666453511793356508000187443961466340968926980906197971638948228151143393580303373011617991309653920634596292487204078774273723159314625384316367662036286879525559075462818281790553802274182366875188829699657253616368629992809425362441711810482277081193515179642091278245072522984219837378614782251944163938205740274766529683079607598326091178535917274767816316743444838480140340009207704756939084862017271101049490756573202864810321804444373902312495957139299539092898114893896023581412218814003044584291997546107331023305872655357982729908592173142268570843851080474246738015707604674124932307744848346213915700498558680312344428399053778470712945520571502950642490084018539360440317129415107160837855704057034916183057463013917769429805840350944747470583474091700016020227421744691812283600614259838291138683867805404652565619060843028382074654817359938906546987433777674763976349940450814279172786890265047378635797046493496082359494869006228644708549715240081276986654249328971570440769097890634290425965172091909326545500336690865244026148025106522779714737115517572804433637180001281962631569172724571182136851764639644854036164343388891976036841026585213420994360692364552308992933121468395853935370569713976395246512140898123054156953129085342974384362529462187381380688531372960786719725700886703562187125556877158092996688388983914149778268202143543916371106396470599145849234976610566151439792769898839567817790950200540931775583311594920671485415644075307374654897412161114519776246480046112514082671874657278232381926875773520461301476565750067307229717209032630633275039554836645952076417947996464612653963992814830602635291973036327803825462956551088460555864318127369813854369288247853474822505604112122276573285660781665132553874929604248826513783083688420011260974267563331502363880990984678372704479026676541354039868021111111340479887342571167366974113223387979374954509757934100626199230449098146746905820324958578040267468798907739820649521711531936110319598202295080189829894217296724004008270583718618900022126767317070027389618277109133911359857003638029811638533139539595707386238679182365915042351242826264697711799408540095175581967031415963663591525978393261857279235298836242445132022461812686979359133894915435006956)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533530386369204688389,25962752021863400093072132722693643,249922448552422044946299815446302201356,35569448322215824234008,1388511583707351899764328698997666984761035,93181881091957907674447622463083922626300694468305,32764840560311006369491,30587141450182345047163192283666132,285340734711818994744170197,1047163324440119480899013240066252019604793722751726016765204047862925841229761374177163384536,8578361953813458787524717125176905863163018450626119215968818968078042484832930781529252599600861,28382839048322953546520437451990324315220878348778948587353501436988004063,127827554252944272681108268705776527102466511384102197803537352969129817843274499289421538,70273941125639854569549929748682911537407724429893459423731975240780366038354808219463517032718178020,127827554267771088741185659451673281865439828095099107589716228929617606677883990433502952,15603897608054467796179531086158780724752979373608379631152975309923508432372654577560,127827432836138509235716851651064675331015393791928770435847351787787276554354894251661242,2476152119350389026202514462651,38633489357375480391715662057047929214281244591389791613569131491245930331237665651675760440283505890013154809805,30506962616218127946426125511301071,2476148492572930182314990344144,15603912425822614765880905741461530855758445525037487753398379806849488133543624087505,1047160837702409463986554416844917849169878916134051088870636601173175920701332623394299877336,8578357881233840219015948835562193359007582682993459953362782804048221911290144258529706361395177,232514647397393963666509482563027156827854707326671562804633234089596303611882,2416735833167861145145346496491,127827493566778901502687245072729056391820507867809343033222777693486659347532980205557748,1047163324622289160945331686449610527216014197141435542787274239851283053999879730502954817527,2525695107773648276458404780024,8578361952818933738919791635920119226965668924018690836669607209928995170873526784797124976351226,15603949491053734400653280003210181819257891584212949604776296459726913957346359023611,1047163324440119487231724579317672299617463177579704773416710737606026285416896426177335302140,575684125701257985916210180649119773367977281050991403049571441642746387646438812854001616300933682993151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 46993929276583099112341300531106059128638767807998915092547828996564034554957634455108290046101411724716205138006604389942612211118686675719470192149081818508437268987120756639354512577759432130224677751335346430166895009886944549059720247131683735964476106341387225898293894439591349490957745387943440390866984310732505896858666518581282741081918948786935200752415769276517717820612026541082962080408898594208591214722620857589855535569559359974703313332463946349603590421567838817770065806550699319327549575535214315882274961945546662818951641566458216125828603613674124919719429926042010602577916988081619730528641765333797475485149420755563431616354043460247140473009254175290316284783909494175573630212116415296090282120394824984367578627187613975702270351080973753883583917477718870585228433997449765732910885554144786443607061681903583626330222628316018128813064296934771143333481709225560935531959863006151233176025831346390933155040372029804338045283669688195358422647247643875140784862385587492183616626860085264157363183974369335945961398721767266245265608683317611728487795074368200831681402940108743335848136734069210070991568061107025345033013015061381454980386179996575735820045038627650357661998048736999287025947753023178676905317735162110268336605167795087052701893775180633679900131570026449835449156445943945779334245452815143115070046924968758062040445495246322004047409906650893613748336339846192409734179961306360284422908261452411126478458611365288345508718849386324191058985287986475932952473384704726943807372644693633969330106212017609184233423339312388072772898851346083067039833374727824811453607874011790005975385691406942462611215334079380713164872154976864095090400158822324444187110428176790290678500470311366050345738723846544098083125413100237232800814097244871826155803598474827880948463308839191361762874220441260304249152474255375683701722346222683193560882484024082025477929541039931955242716849099801226647907929508541029400257661489789285196004795711152888687178225020438254676536967699969170098183504771155068666847708031343743634319598530047713893107777960976998471913637941644255254284919086852562208166273516225872877232560695741735806175441974007967431611098325863432197396406552358290280493287773880691667506352577298976670068697906772634543502140895809337158030815825354852983493981377511802106059402921622247588916229244491779209615250824491210024341397528953396807830333238666134919602077588492033802125950582770803178207498375258459001265889647194328644689841316696178785843925415310888733491850540444238560051196966853938432723841939488666376949657340388096738963937653275668822079947171694078446658276896598345796637811857649176017512549399609362042855763547328585306484096435430116944829094009158121113063191558265978605432797824849784388881344844235432734663967670888801421306891647378466615025003735678819301362700423006438705817418533056520345506703622494523165636023413735074125293299853633320662602781840973735503994684724)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [70273941125641843680355537055508048657097075516453972457621697686693580791259841141460901260814096384,80427462424211648949038864447478470657,1047163324318717497426732377431655179072957632326500346273145167900136084091937425274516183047,575684125701257986910856653468693057409111042872097481627158698370999805909655711068781952350683816433678,21238995468216089325433426099190683790593281233947004860425463746510245737068162703290255232516638704805879500657688054765592,2416739461273719756116578146332,1904772657233211400900821665790866787689572664149986907289229404964108853742311667,1383057095166909294614437485222097131116788,1047162826570418516849350686401270380393458852305645921566709398101011330398528052160162076926,2476144861072528324441068771584,232514205631716100647515461683480357726728981101266892701725190716766664169761,34240472021809630517551,37488252071820866033969,20609384528984006143328777096272178,162184964378319165392880931968048699702,28383135627484355711147419197748241571782464626444823066262006130877045047,1047162827116912722029178112849348461314976234131546653059776234119596430068101989345354750278,21238995470679616828311063930423050959459707981449212386145578435131035027643377674437269357920835632519013390406164105042258,308312981777803941783771476,4463111961712270208119817993653634665422296138084474853725,51227280873335654478447539132474123285204707822328398116526433,26043881732822558899625518589286754,15603949493766948735755980969248950136731743399759598939744400525955384850187805432166,1388518230334891141754245783858850551535977,1747849758632296131444870512373289914374513,14273685736316462681779745488830456742849026419,87498607353274290190920702135848718194291567138217128915658501612348427408387691075030839014774970747,575684125701241691617874590427797435119742170742196558311515933688662437811001620289724438823075838859657,34240327906621554661771,575684125701229469401834184076207970383884928803253660110478105558268412415061031010470556824105810565564,127827554252935225650844418564915675312723247476281127526194826043786720704909304482666947,220051213280179667255105988,140911798570541065353197898586057906629,140911798837940957806422006276757035462,8073784541903786372922437686621256150699383239,575684125701257990889988935165359884610427496258249308611664649067902855171639856273789639102081520278008,2592650813991148469688298216835086302378484083867116005556161116794689486201544123455238369176553429839042943145888094719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 863066105878437706655371225900656226550178175129247456338561640307251611375939423491136223321783987362108013178584944612064768780688744760683341681471383358187502728044954992443681018709096243573359154387422162760687213184537363844886937595023458515565816771890704564568141858835748069053892733291236751039358490901803656005812644462892990703031676790348265384852540695078582857749325413515628627601331389946596329527789958748224230874990323551866272828238867594512633617612682546769086734730710395073879410223989128640870460028882654467973601119926236832305291947231956993896786525965074240412039102918484416192700829762711601875952466747559446717899333060807386045282043111193020431703858666524933675185592409716337540219633951368662555186470002488734236846751116091448306462741510455508408618536154517476806755402204495354506882783806709578966994445579377385603759398030871808494755866250982286304025771782204024936530522941628351588520504300899029235065977140311897703732436133959413886462580459263701532284638127291616890075889592957854301853913169407267293311922149050887096694827558056918279982414226240655443005883616952569529293559328167710819924936645243524082388086331528741892137746748406836991660446553792181534119344449930026971253203791693110320569559320959693788994880724445676487404447513703560151405469343731007628371296579154526154884467804902457347147187181695997771841677758227559708413457026268049680721027373127751009785721892538310825121666442235510976187363521853259734351411816918975242304324863741481510296659346501887410342913608660890757903913617176720585994655446877682113306328344632353550641603233184407374143706953771576639358049278759163051746027671463361279224281497139028856991362421440780081481423530159237138757753565653598797558846674217393860793105621530202874216838551480036756380947837280002803575532509400269551150509327620266711995682625128527338954677144220382337712136877810290918480209908011424804143338425729948123346891101437442371874874357663874480856411753616313807198502319415102554917222284861903131178562688118394907439299095402275689969799733850168073847509948253584955377322281524606507698470243938249746018598850456436856624166509938072383497226953000695074820365841339555754275624963568813930124472628001123195981920203827152793838955296073174562134961376168975827419803350959282181457427079064414388110517834014800367772619676765747115347902330780355409819240248996683886827355484639644969445560656352261719901586391896044364852709273395407046629977154430723095323006247777559698288182629540963268452693698742715954659658923449066381583142229784657831281210357929297060580876243561065388133871430332528435090519382992290692526641043445915846341250685206266259468675989901178927759142037528449204295400860685762618539694915233887855936987191324407770467873419423323860363217819958252397475086010740057968812405017049233824168375895281529430754332)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11463966089139825985240023172395190329366518381,1742414542274605351886173826491095222065775,140912934652878762299965747326587148913,6179770397675488742607846323060050417842005842370404260469,15603793827581151488567634486423452992532796984393984279379378967750566013100620257910,15603949493766948884063665635131551222340798436022022689110316284562776350769565047532,504140958497269177328212930,85080734133505068915752721102109678533,15603912438489141494567279501040893193576801233861807752205343956065305066506808105976,6228810257541271284115667431133767473821800551188246174714,15603793851105505934068135385938337673360861547250358779376255617804202682660737162236,15603845718720392355220777240992022659662365492557928111393653508549553625893694249983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2706863779086157495944989689297009306736458997365251400300850931962274171631530890261111871162521509241469708757575131942579134645421923322070380484359260967121742188057137870815463768858669451019660598827391482829717029865345860669110419121443362648507994419489403585745822124276683938553676043400926033174184052712393383500563897513960756127834667525876256583683006418856350264970819113158834637693594255338237133155380718960053102259336371856775303525120279861484445142967981753268225845420100494742335634220607174151610783075943795092432277524761690260430132387459486961013034638677422657897337402643645602213604282675312073402922429987958852652765862434810646380844879232078421430372627754004366821707219185719107665424986041278238608049191511383726030853525609301907311936579797143448657854409638088123006002312752849415616416405313732452706059476117216697404244502524359977547214479268519769167036097686643136901434438360927579503969243545948487324421131496131157799513186489409955395517291976613145668944035084122307665705329048013125579621175752926997205447234955052001830893967016536222665367080581784254704552255231946571261711567370242770598519026941041373268644232898447735370108221492734810089921635527228258860302567922100185972703470517046269786942708539334445287866683712779257944549164857759294326832672349271691631505080299232210730286932088785533231834641274184052465213812113607161489933500064410961377804856041054846781732149693050016040842405742420928593644949714387077792185426387652595555981893225363785740707594082089404121655160932992748756544417577819001800436833489943020513401094136879147116358641709389286216750785933843008201273622222514675474219345845849750408658252960436059796526322126676781526464188638239704213515838136600669646232770513451109871708218242158570085326458781267373501307421335529579223824619647117219455930519360401716849667848671200361505488210160053145290328739409656146459563743374317011245805213523518318229466791953054316492654151489774681547329053275526291058181934546149363990764763392683458101659105785319495862955213035569909128105208809518404210912054385722923727138906249168981059760767251002560033188853613300673260310555610769754004838412165482755223375532864219860086234489691030039411725965844313989091499075607678017486742959239141283110882118161710005910128901326511499207039398660537064447727341980968303029003557787958135144625893940615108217997163314785984021330028290967797131620572294932492233087352227488049022423141742009156081922097856726819365045398072214196674846387937129347180348079681185489764084759349668594873404348044569196226654068419162647861368516173918215724606141102338362698108234155723086325760397981996365233880242549174078922205292532443059925187994475038131925854694100959764357740315707246322329531571915644141091211184551237768337968100315092659128500166378962551876)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38633415945259605038981098820415603774317402124665339901197161104943933885990019287362750357994494559752947670044,256314706512447436019899421,183777976401605026627984414,8073784541903786511571722086583846939401296938,2525699944067294602927847087256,575684125768015735896079909269939615071840259772761578836891530430039569777895849654093344323712762944676,37192960029468036308188,4716004358291584892161415048807266364097223190423770471389319688255345825470289227437365903866853510660136163,249913038346299138246847887147439758566,167502525477800362327216208234809531731,1904759990706455744704957135755252256311823154151572128787775674626898202014424423,295011698492852656843922821,232516193509913501086526082249861668419137288104216670382620739772166938992119,34683139858365310705145,302267467019820483630145019,1377629194593401295419422526826369738513919]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 582523806133732525602936754643788648773555405581522901879673763944405415841428903610124719581879838266654359007439933544475153406777832358179279380400346303282752457317209472520644273705684938178217124525785994518090020161255476263744552205296949172640506557255833205699033669544857871733922079811988982731015887631192427796576632032616876744911172627397010208410311541337153320204233004355202046455879006432963155768921756537054524663106368299573039138698073513433706618958521828688854329796333979266275976257738276128904755355003771605144531179317951800421113306814469846887512560172125452481247459713931205769823190986366010083069273397002744510212301794769271712438038870885286331645114010389345340665942818530617014032250661207976134241922567977003957722275049323568505994708571326343335882070348558237372916477425505292808612088881815200230297167671730499727598289752962265648274473897017267696613635010682546814454055296047130772268868998589713532322349301419439270570527535000484035276687065099376749052606773225656430764219232690984043483167161083516626129842429167534841072272065823624305297674458189395785547289895243348285592153783147577590724932538236412261548356598400213211460733678973750322218512233719047813642006001226983525751362661316069614125753170276304273786991580996929407534208869691839721858463621706443016496826989685490576753029598314863451603571206188022491569917920843253076324494661647421544816720672077798233310443405269846023148281565985481547203684292060902559578401646021418562230828142876957720338982528771385258428260976050216286007946899884015332732198172111461392730070180138891610349120549439231940553297745564327131137761576475261975089111572355429949553338258938974704574037279470176362599098978885475274354127972501538461204633608064881453736014067172834924397909657921932893331721352445096583171468609252310893657131798789880337678009600098784951624220841237812004566587079133862139246983119901803212464132866058199342447032014350102248010429189622839564166489319897833223832562312773424580075389579749316494649730917555337129936168612390036496640107022331931065681126326150034227204432874461561718410537212824958851978873419947835245201605803414473891737559365789114908454308266911176052228561731858064984410773278330405131398217277546317156476006550652554784419030692681877147752290385611050089973479914640360026583797506886281014371682083461642299279888092007225913560852878166763093189451305536693121947428428044654698925029672174778720683229316915136610100550050483599233863994313839204751750424934323712875814210149896620936041711027440265847963410720088807653997324332144811114826671760523693462452920840655450142681173028701020725185614036587733194047650414407915604891182578473339339816821644784587467633353420020738892059604088354783616886242273047301771289230620047865026353696506407908227487891941)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2416735833167915194939288755713,268409573888093161519685132,249915472354330091535148655622437477903,138253910951963632938271604565627903518,2416735833905766943472515980840,1904761801282985376354298827199508835488975378649740460025414879000653007363677841,2476164203885642158507327037096,10884048715315380472135648763509807713941069486,2525624985795799388758018596561,2129510768264001333967905726166,156867808570451336551385125321852722912,28382569432401035378975540101817323944477122372514556922973525012338613985,1904772657233211400900821665805834391466714040203833307752157649184385326291787625,8578333429341000367523363809426158169775168937518855843611435989085095804360291367182497250975617,1047163323711507479573004013415761209203844728783284667582746588855549179946246843328956899212,1047163324075757900486370899463031208281509413540854381971143431058700486042611252787080503181,8578333429341000367523363809426159815279726258724897998667735484746515601144341049905781001854901,3464772800813657899979001335112402613039550953839029707907313219575735,26044921606082926607906656799694776,2476109802223759500195002425273,1904778990607145312579745260434361747148875276791747567507312650686383335129653178,15603949491053734306267131765533912856461787836365211428923865117146577844933573386173,308312391481982578569748414,1047159842570336119405955720390980996601978793315078757385107377830715058919340925987251462091,308312981921943310526554060,316485695067274385345403983043983797907022987566672835935369782863834526570109050924557627415550401121899227233820623,4716004357744571921435847892931559939202697742948957058318214210327099628338436633306786586884706306137956308,28383418784271511828563025917047750643785131059858538900708109008975601623,1388492970459206327470186250015796738793434,1154361419132374390593065335818717022298078,70273941101190449438928199199733559607479339531881581828363794832601964008084838837345180089368616930,575684125300715599402700906433415392727907383942679372193878669346955701461229005687467570411517565116412,2545476761845482085827670679551]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7315966094194926216199347571727030928312668393269499770270195004442966133353560687551410095466580660083106409395664426355241636915104225149531878892662301405739581986801225548211611192455662015868112423128813225949309713186813491958700826636376710713214491014624783068608107840679457581901035897757738391987738328382383618960334529359681638829048489000958091267267507809065837583978618826462497176604710456695331030100354166980185743081138274544995167666383354008529046284959335448710094828087284668145236388483672978632791207442691778382279544041645713122405455828857341292049253051551519175619605846192987124752898481450246165685066131669477428782477260461961073921076438334132757134440138195250441093100454590106930377846551197308237643455893522515086230572517902004098355629234627566606677361114991169045518516949799573232101173152418803751883416879329333006059584418474169539719387270935562703344785090085125023022258934267098160587511710287699271581992134471783535243502379654124205956793402167150781247387618574197553514171830997824721723880260526803881663842642685568171646035132874622944630931668792239211798145015242873515538771520086523295270172308754681485387693062436650564318037449416228814761402589905372568160950890543300347086852356051065964515125529854041585109888311140948017176107659050686709446544565344072679192435635988417213105775061749091197174129933991858627437530369006506146082011445033367934127537734947415837821140911590572724199837781752867507895478457071958420780570895132360357355071339442884712650602579681538577049528707272181805918022694803852163257730566077560697368218221667385190929191328667538729700800606571399669867502237694574877195675534782137476378943244706941629451030236156703256832921551114427221508236897992757737010012578190547491796314566272517299245484701441438530192622695339158924527440431926304502328809762338351968129926252517038651970997816070844005748217616058788827444854119867958661691619275526107457388053626764244197878756447539422740316932330953024570492999032147325416289734553347452800716686817757589576229576498363208900952786865785382156097280841273607471645700265803285778830485673769941217620037288420262633735247233493592646879291597739127843598357033312566518167862640662182776197046619481856283769346328231440156760016955178777832711503788409310903718787016101288760914186035388126495725458806291667200382946905548942099191830404007893519704075196456135039976120871709888526225787123633941619888938441820139236739834990298331511736798754854290303137115421663894560543348703738189625965822784394182215223764092778287044209247241633283306294068073475651231220262614035800280295977888345717831887321066223363158788985467999042624070823259294830771615458669939966275625916159548218545373912787067895677900397765769004476249376851906826920829062029369394281405691477295712334847162097291798599398903309415473372366283419674179066416745205805886385015779457228889095305047231594831441744550394672454429448480251656722578024504791364726186014)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723878398533314149815147077698,2773168248785530329362929950833,2337456890013122228009368133964,1125555035717727387621891896995810424908734679542145370,264782796933714012697239900,28383324403065612925601328399641316945695469739284261521316008271627067753,166172485977601756558102564550025912684,308303831273901288814616941,15603949491053734306232574161133056357493361909698200561916485797398632565840389513585,2238410805652363463629657448818,3179141250915274771736566571379,20528066698291410520885779509715322,411048357058066173695500668,270826835087190140470206846,308312391481967185406959999,4288335526114975498046181876096,2387020430027524740010880541057,2416745504574418062178744148354,2416730997464582686627573932419,3763492480381300674281539543430,29856974723800044570495395517997447,3921925832277013384419533463945,3464743178317299613007003731909922600280332425583047546653153627644299,305890702469599640033042828,15603934659714324927640041216333123287754095745072253182843961718060844209340068831630,2337514919485481402737951383951,28383122188653055271079028411089791592297900937284556820374027055378899347,232514205631706230231642045729237348620205131360535987769873762578583157383572,5397395639021407137048467986849182812005933462,295011108088942715088806295,275661947511497510402859416,45677323562231731524274072920384882694458347561369,37045314008291889783195,2238421686427551918456736686492,5397357526731373475494443725714463767805501853,295012731672674566862414238,2416724951802412882353000194463,295010370201160965587345824,276877220776704463463424419,1904745514707247616794863372770362924532904865231245679526307148922720922733814180,232510008857630795804806853979089233345303255526618522017824912510349764108711,36455018197933184131497,34831632655242214121899,28382919947911018506029061862341250929522730492942274872764592024697348524,35126023839124121133487,297428959638095568348848564,2357267556533577324573147832757,25962752021863400093072131648692662,25962752079892577376412466640626103,232516966626835627596083059444550420940563714554374974570715368503058516320696,20447154954256206821151155791471035,127827372061033956137153301258711489497043732647263805014066086244342822215629742407590339,34978918342278345531845,158197361104602996403881832455363666379,25962752060549764262578405214036429,28042438110221288939983,3549179592655151569,35568511494295473496530,1361287663909043520254777381361671472128468,227305653569584767202828758,25962752021863400093072132722434519,232514978681218605395089164104347411630207194772813389128487582224256223584729,25680714168521618858459,15603912432156651038180296352550454839900801653340792791834908552975318548727817216479,290167582453918325531746784,25385314167316786225634,15603808674302290281095473688742921770917102654659703139741929098886096024776043569635,295009779833293012843766244,33208084954392925544934,2476146074573644942872926822887,3763492480381156550297638576616,37192905966481298563562,232514978748636577835792060271120174850545599687259809613443742963824627458539,2416720116099134423836301369836,2268172147088005049414071230960,2436561009897618968197820129778,276876482852898333780484595,290175255524937218701304308,2357324384901914691888170344949,123626479682905264308842688850356740599,304684728399169200084918778,19311171596153290128352630305923581,20608502989935055848402017808982527]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21031499935894837334386025787579229097085894852690793301268569009127204827323821884489506507056867765243505693457511647995306566756513146623073522650063165794674428098171963374358991648050361229779841290582131201301307613402603961480503684616018533929800060495228020335681542638571618669793444723015265980806770386104148487808375383230166940689511876684233066044284429488876619022780613661158649589936777049443874268092464939641779934002393450546634149079422567235324383968185234046806613173928676394324984344450527074301208193561667816860768337003191419462720158946067562769954780887209187366465415434432891397860214437803123037747210214001817580413219214238137017479021532963471615628433931305983383571809267787137712803208812782448007466069983938277467825583434778394924556085798383727166948794057908558039463783310298640074456105731502363240111400940958932208162913927908923129056445744500102541096694411746109728670508145130298062473082610157057394545381250529063346999700830363323816074173121473302704783214081987415725082095208455655199667867069568268007840038797907361453692867522443820142314856166475474119968753204608283521225197892586000108008777985904950372844222188797280885455531290482410311123013997884828934848979647275553273681589379797821462289487421335366442891625883852556757598082309717827344346861941911145599442130370482380662436802833397323140139769124981604164318328044510899087309659029824963146069874848516502074427662011996423715287772962347847605223349238343073883731606475488044963313383379825567507777822928037790635400040532855890042275514565261617415709864145239790601923088589167443627291839082421652013879726668571115167154833679431737662891924572622770329512667923938067828521461952647082430817173722692118494312680662612254258673129898735619029389212725945872852858097594473959832175022590440554698828545843768269040620910405939143267555100861019692975499684655510587681434100744045970992277346578266355538536119507636527145153148444411974835565267372197383571029812615437511650158004284793094926665819713445253182052469745134043954165729151191960375643324790267639486071368728401238473226461306736685282727751305241918339747220696408518978272379046302347060480612945994698885527909974460333131315266394700937405276389375047740018796833875462758222714496714842971123969516113782935310884555003839774230591439678603976059517853710334660709185085575182684715435561630904300735717174050515221546689497656602945859645168129207202965216982288604267778730904932294837694024899419932355953893487997262102480405200153269445318893702712469703724632746333514734586400561055704245102671396776146380776029674997795356191288309348594241510231444882074824386021936220168228227261804967156045079652880281045047221512713183485201776711069561878150512928782082800584467607018238611855502778594146095842823068901512794741959864380075274866459402503979776266869972378617971487530289537298112170127050447743186475721782837156110303834381586642426846638825628933844784510296262708625374262706544915671994683525132512545626293536765139602471066693395401340528741793833381512060182744432633660279537875713019525261380528943040810147980434617420756148772872892077224)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2515686400138556622119386915328,207960034568794951560471043,3892234614885201898028365324805,273244834714925284021346822,23041728512206245164304391738008071,168167626213903181131345639724951937546,37634727000958949564942,1047163324440060195349323734195586710505644953090919741905636182461020747263533957348179485199,3763488853161210035830299435537,20365421138231644363140675460997651,28383324403065612925601328399864324397680775970699618704042491886686872084,2387033729982806295956517429783,34241282748907394605593,274454203490631046900326939,28383216564925454221988024370347496088122131961257391341912778446537138716,33059303711606328697374,2337456890013122232409830597152,270830820106540948193813026,19797493857452180447155474391048742,2228539924121150308230227042857,4288330689821401220373610242614,2387036148129485328603557601924,696941492232277942986023552320022304400031,696981374102783336583550101968689448755873,28558900518836120726619945607930545,305895129976429699126928065,3464761270430049103767539044992066773859080112159581489670856268227327,28382569432401035133758294265780175140686696421520166904740622831149032193,3763492480381156539303864476418,305885979526585640750293763,2476109802076023400422259139332,2387032521352242679496432886534,2416735833167915194939288625927,4288379048182855850182652732168,2476167837747515529981718930185,2476167837747515523384649163530,23041778062448813709110373809431307,1904759990264609178777025103998030332986567868155148488378758651496812205904405261,483583610546485832255611662,2476169039441184532649277727504,302264220284781517201023761,28383405307589790582728179828542443930058134399958347082753146303183495955,2476144861367676229619079422740,272040631477986096472171291,212694653870081251430629978591428780828,35049241881443712377145271124763421,493671858133208324219337674613453370904007656660679965088390718242,285334093019179959473775395,295005647204103770776642342,295010370201167567222088487,284125314881608709078590250,3723878398533872664338930377516,3367337155682124784364033811246,34978125583382422364975,3763492480381156523909359510320,249915471938314533914389743569137836849,15603867957137660781492514326645756800920338680348904294113802270860762250047065596722,307104349142302925967631155,3169263123504034417097611060021,256314707251099346485912374,256319134469677043489350455,33060384707474399077177,30831481242412103922122629107852090,27894846130026611876670,1388518230496991906639430156033233550910272,127826279191196503455195445518070905446890464539783212114089687556109166016372912056869704,2060175245436675758910058472265,308312391481989175639515978,10142324010852117916111627854062416,22717170333585490806856248589951829,34805813319476309814635624502436700,276871759855834540557345629,3723878398533818590357076353887,3723878398533872664346716021631,28383378339416202830332339263600730023051241608385724504411438062689493985,273244834714931881091113954,362693684952237913229599716,19148456740462739556785849406530535,32616690140372225663977,37192960029470452229099,270824768637645866464060396,26861720371111921394669,29518339688731844584430,37635645810052944602095,35421856282648058962928,37340443892473248228337,31436639006588096062452,37340461887071689810933,28383230038315764226413395081523595056960168724997658994773163306034045944,28382569432401035133758293169386310977537786615981036678287983209670943737,459410703171512495842436090,308308554216915279507203067,308303831273890294772245500,276876482798848542256014333,302264220284781502705279998,2436552547416935755179082589183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 254988728220418888123294347649225603089642127342747777101554757245862251904209479211116999524002690517786695411509465181522140393151276606800336943939353193756436378865084607905195916263190788959188367222792098389089848964429651506505383448159332940647206880475219657284509243841458403257188652165951651607514097669712235542587667841972078895791088492015673436657489010795806065434204144039957157915604698691497435345199729678559110012366697501759293273170470147872466000652280158053179699508367869449410884599263263447459207170792139514233830809224837679030448473064393769229396543159594943480351383776825793983916902492413590765871879763017721967459976481313529561799280935762657448164670473962223865802913836355319388935301141289380341970867705124902258107153198741375592300480877509756420181705685485409705822932448679155200524864388598271434873639281649341686776954222481037807145581686991779257833651033843554341283678255949744623615378744593277104560305550953143360682816063901792957148047180261840553927008865539150656904206511946748319287357797703947146913084830132183597786453921701115731648580328743393894272404683673120509369997005487998211314044567006790170991436302085481977150342874305369250532412313709840235786212568295494146414405530499511736805891307603720222077290910428834122637666940786869654810246547230095344965873005626634040467856657002202119886486654348426236579570361125542661385120264101759565422098595354486054213239321070337698922179121606221406075276690472853068994734328520534115657862114642284822943105188727933548419091104773598622932340964864136597019282472960743953024362489543976839161928062075408577730729058291477858543798432061755892441040036612972540686573585840281244364883999170941559104189382274827155556222057807137237652618062370857066204225715511468810129702940207565259425293219245333491686302470248828605807653223556288137607622897752740965935309149352810626334104235387024876469778164385944863621388747158873796955515514651655195816195209992033345109264270846314833824484136682304721154132291835694756493481001628836178137363567774119490536586216749892981733937039155282507252708876812943289756392533983586075167679332189209227056961738600549533835176745754818831850888937867491869577918690432411657956533634460377736341521295797642468679091669365093555045084602977413741785857280356753118641349542409783228760489426519301023675888110240384289978340586812237730954443391558842929970179987923120279912886702285770067207931917364001850120087969922123205454631831237818334478143902918931245548398151985045585274903411119668795712968661719036269857791187083034396238638571132937089305651165773131058043193138990332725052988475092696179996212278445368229291221265670519018976528503078087007450632105988165262654342953158623249092162346062206894539976733540342592017597183924123602785358648965580304416419654056087369445182629760777275024120574249525499145468123470428776464498643075001302922722077606211249771700722182830985703085343412812869876879822940509179585445101117324892091818181712119957732886137669830398527327684856853658517276311903813652706389683432307475488698031967441324407756589780087268223880374235126988940910924175455947239216577881057617707893999200213769970739134648984274800)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [284131661318247369256576006,308311652477198167364379657,264782796915679820830974986,454574999820965605759788043,2505867516881275698350313874444,2486073775323033812326495167501,2812711000024906160495431033870,1904772657895280284597757032345461827299421929537586997859133112674118607762793487,4248756508725117450018513265680,20852614966144051530118307363595281,10142403270453049909069244167627794,20284578701906152033814639065146387,15603845733199373387394650901474766055664768414043528667039778489853187203228209423380,15091123008167146522075523541246997,127827554252930702853763738536512665437334639228102909671143994914480204363165470743766038,166172810535768285987940306368754328599,169496854308714830139764693340192056344,307089591692866598755804186,37339633152170874709021,93909598655321543795660620952130459111189193335843,276871612173775768615232549,319168370589032993079305258,226095842306254599969645611,28383391801286776882427685944899985616309522621859950290659398444334883885,2268132247813176961412035650606,28383391819379894237933287224691344328801329125011181705447810825215452209,2387032521352242677289356567605,2416735833167915199338140574774,305886274782577214113621047,1904772652152959914327709967236985834750181720735055284861187778375073294413898809,1904759990264393469582597169992775177411081944491095806610277686591178704306480235,307102578254871849850676332,27451853801176330839150,2228535090779487476296339367023,1904772655134581736007901301901634021195404127748078397243436841418884549738144881,272038565226472660842095730,2047298245255517294055790867933772645672051,232516193334612962072728945747815507449516115278705223769285060727423336457332,19797890041790804217986280237180023,290169648056909019190174841,308312981921837736203887739,35420883443539787687039,1904761801282985376354298827199508835622828850501760814013367914580013351022011521,232516745528286680011229177175009465363906285492586631512130352267523972310147,2525695107773648283055474549892,28382852528296287121870268531461299353149311297626031672285975013833483398,1399410589795486789484453142734697555502217,3763488851832612035582506214542,160191284663678515975019082395018634384,232516192889757386818057683344360119034338829029668091340860519087409399243921,16771543445724932110229322493013184270407836818,32322569069099636368531,307100217071630415028069524,290169058301530614695240854,249913038346299138246847882733287089303,35421784130494945862809,307094019488039190361253018,307100807313386580942824603,23319422911065019688093,290175846847588086878774430,290175847388020042164216992,307094019776269566512964770,291385954105731089848116389,2416686261453242200228716782758,23041411559657060924858603296433319,252572792570564107244555602068406969512,423142632894712304760726697,213351478877943934578174558548930471088,2416716485631804297076852040881,2030447760270347919835995940021,2525699947904541684425098732732,3763492480380958365525756191936,3763488853161210035821708485825,4278471909355921905637562000579,459410260377623521054336287,28383176108547193041380747240436142576188966105175785478823302343578002720,28558900518836120726630940724340002,168167626213910435128985185269029414179,28382569432401035403504448221865143893343771452660449173712198956554822950,2416697142818690463012472661287,232516856212355944298173590139610032074608630401903923198940141753613899703594,3723878398533872686337485448492,4558194811560863022,295010370147117773816505649,28383405307589187784787187699589073378522681256055811015310593367129105715,28042221911050895467832,10884048698696947291543224526395839742602650939,127827128864247770848819128221234424510544846111253342093086606339990907853515960688452926,351927779522108613116704215409029075916623119361209203892676582559830602032447,369115667768272735874890533496256187238620134074646974059877639675477930976576,358260159402274342553930753651691695877376073012243171181178491174736075072833,362783287888107006437663995253593567277894431788244755713969803050045181699394,366401790676773137544650588535115064398309118809046023340202852550292467000643,351927779522108613116704215409029075916650370725840952835270654549303325795652,355546282310774744223690808690550573037065057746642220461503704049550611096901,370020293465439268651637181816636561518696554465215542023841830061067028538694,359164785099440875330677401972072070157452493402811739145142681560325172634951,1047159839655917738793526298388353209525364979784447569742973676990129204742948412216945354057,355546282310774744223690808690550573058853099737773438848479249473006205838666,127827128864247770848819128221234424522523314066111539066646069229502112825135686435939659,369432441470331041504843807340308557385953396617821797432860070906393215896105856541908484845806008280189545279006028,102809362398208021723623801241964628522684370415064876539645031235732393742129400760295287944596628816,6302379016023995362936396073950821537353622564765420135766,1350402613336522240233946066489203585983831,249913038346299138246847887142071051608,1904759987393132181352846136449173572555474784069228245533830346521872527759254873,1802649865275917742887087383899,295005647258153567938291036,218841106670827722264290654,96247610191272378815082896752567098140418999441019612538954660172518381851200154939545860559199970659,25962752060549764244564007510254949,411048357058066157857318247,3367337155829698736953710191977,14767386937804262786594731348731248,169494744304241183996822508280997553569,316485695122340752311018050931099497112922770764033801799373050597207043174893325299861586428161225543638817891591679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1193414525279257573802270400146127301794872874317131353613879528315736091098636872825038346187315639154224883505732375948787883480860078556012418250375883077267200580880153082405599209731095478962213844044219549969669208096095310321615811933200639317069235997094295532051068860359343202215034614960554699752655588984067871029950499463084945297097371822264116822861695814688624429064351932389986781127037905297054627784058460620515801606258501464769903935393202064103226212582571690369890475587184346373641668496993763870340472037369991860323907512062914818775546466753322755410079915264671065947896437179293432814454660880221758798756205772596116321617135069904620735912448226927902895196220779895222482535884172503018852924809969014996095140484362018048268914351332876358272074595547057609436626074487379407319982158282769543385687976619372776842147629960949822390728378874528802938332879296250659255111104731206561669306035935619254455895020802217826821770524400377008205757774109342218625018061983924907141606397762702064469756017583058092455121623853892320349422690501674233076430615674363562291297921567047730836526485557059537459709288468188937755419935423071708753732680069318808258376452158032681800295551457923991451122865194759222646243470889281592234938547336690656305461569990624619913297098410391122987006599588684232130099171595430280536891653329988975697156406727701560910329132348071096922478827231561355997807956707319054726732299782317357806961221916308440073493424186590990331054589889877637667222850474835597311839945287298271039113093484893175074426039358758243067971499157676662281604658170389923222655033196932321200976416582121749478573189557205117922701571354861813458331666384475102629562532977292930744967655032270453040206255048748018340982251643372331647236662198703161529751471697641473338487127028661103598763695979756746575809744081732573118921551344899936902656555674106794899712896723027623789504824829722401060124261356551335637056413711244150923465131300361269607058683076343561328977187919668918310631539563600856045836383617961913075905909747326340145195971705848154278526036083867591889796193799838774372807796125563943704395416046889460958132994593896381765011989376725517927819632467604849392424046613453090893393584952603365251485724377060865539189227558032689229488049976737966751085945685603847385750378857887395840170941782885418826797049194795111190531187160462773362520754835416645513433623216592118537760268299163328727320149342769300227157721546856816774291587943697016038524222072002601370043303946328024814601308528928711241691596388051353186098103670324446531649395943664569075226157661507309401189559964952597892774567819300155206280887055568519331436599603665918374702857273394827183946895415386706388747896689937217445287203451420681504074036124609140596063805558625320001365388110571490969951260554593759235528497109435188555853349061365741898699343069127749957698044973790421447261756628612219743887453507134905480545169114081321802432037048459159640983043986164338065745195063318540235156561568554825360336825712970215794355845214414496823355845098782116285751018857237698614955353187776294468455547571937201757865333921015052874710118756740435947226593346247156629823601944109337067546042628926138197815507699040835830834484996833973409744274204393179583504422165313913096016)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15603949441293136431171211838236373174641612839518713883971584606107939455404616885852,1916702915783829464412121803398435084117598,15603845733199262770717020536630314052267074200489040084511562760701644836531499607649,229719372543494804548068986,33059159596418252842620,290169057761098659410781822,31732093114755835897471,411052931922660649335400064,2416724952245188803124070229633,4040782583748739252703300101763,28558900518836120564490359022724741,26043881727983313431868122499688073,3549170796561999498,3464769509202726128686719007033840651188455932494795765565149825377931,26861594019615182005901,232516193334612962072728945747815507449503487206542475438974270566298005546638,22433835009961551111825,26861305789239030294162,37635321559668350363283,1047157852670239751580035681665599552071340737024779847461245326890913410930742868592747783835,1742366690066757079198713634446748274173597,15603949441293136431171211838236406099350498630099655176583496038531806264252945049246,276870284008211258962716321,25962752079892577376412467714369191,302264663042668083249227432,3464761270430049103769000680439313385101541330588848679366103562888873,30587141479201287606885084151326379,257528946742000473761556140,85080734143412216745436372754591622831,28383081742151639432549543013682433086066993491808905962856868636179474096,304674986644565524322428593,15603867963470371945510863288408552414580982414399799192331391305039017534319483594491,15603838299885049892485474740092742808478921636099173749701377523272545309226527794959,1904778990717519334227627646096748059768998929788742943672015057621533562745300917,194973536936892670734363114764263797343468085285391447111754967531196063412061370275768257,1904778990717519334227627646096748425768845464287507559356382822426942356155443154,1881881656486534715200091138009,16772076944665936863558944037448405764874741723,11676261238438506741059865274605108491464818786751436578581278238663929166449695229306613574590060705240893587295729369160225823076034550,38633507694158848574927176527270573533395960659757353817058443425908514982612472780910658821417001927548523685887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 88758247159689829294652882943470589833873006438075103419115019372500934599435725709799027843476640116010071786116677381762146244197300924471590319882281779060698589727066451266376810309940511890781744216091435570056793088713958948415254042211111621219592985642615390226192329288035595521893140654067888017355047508937783079904910894798504042607516018657503981847038391350922029407428558764744702907234483157132718794377477468570874556080807298551793594361671615730426558006992798010662091084424442717245112680920216781292616274091728130654561816100733344010604745120019344426373203704220742899704351778890085776577214772610422880929597895289518707723488417708452750547226279996255429020250745406856967850406794986586874754255309944758622726884119232735052446197432758636860691286225861920278462131309340878343124851545495215575704967070504343735585088021736525050030318601386545715206219031272722385315488359710243055331857859064644476183955515127050459389453650798908199210658961585367853030215603501885936947200373610448558991297676260724524300869957922475653967704174133232737982393211775196999032959747637337598461425135459917726154125914537984888485906728607886289170817955800666949269131553922468380341949166605656342979833049584801008408947839781661571846807102168873524333886501850961679966048296415419016737156511899832008364362249236863703347172949988824649303987713118756935871365297479608966394702990707680212388259069672911964928598737864122123095873216346104942363353574567548470589868418363379382391561646855510333854566669985238946007245881050419190852799541385792805868179974897560042039461828553368220467342322730326573598838408532986882052609721013230967650361336933565456548794053580774843243494350525120992171593899114830717248046251593633729144299813647774848121023425017010371656476583971849078540123309534321486296668774656465211123743138388559009613410657051229194226534403711591484566525509182451355276072512525187794461886191165282400843886967174330031139763611273408444488271485173087120596695377978154130117040985662626371244715937226857705809789137530639029835841914052834292381226022827450582114848555769246752308374160297100599689702088046919157630017101480985778659005411256803919383088791404835814144361129603562120327241844206600513518868817568076940602613480078971000590712802732147178692786342713749221914056799370110810413828972705242004117886972710022211254019824219548942446110726094281616742985574876832722049985816028227008836412449765416476402611418157918621791338649203804513677735190587667979516204107845569759081879441388053978030887056978175823395277201582431282666223005049292297157469614980499903361077947304888586300177617141143034233457350414463294280130767580389091560115302787498275111039557814874584477142133501566948104787453471600946584556887324357798074385179380300648518596131383402640687973398558730796803291003327573585466657872617880144490335661188918745969552812457308496356560442222909554673748492920927588526442553861121131408161722693181243508)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [494463942923017494827968572,229721734285345357396650046,579274657343784501690655370805927760746330578144090486994442528833,1904761800730791763527260291693423948486408889545475227053718033337077489013270596,25962752060549764262578406019606606,195471103006913983052674904942359407287402648682660816777589705091682935363967162262661204,17282643431280419404746526927562838,15603867958042176131625315649153987918730759783937725909882305209109693047322142746716,250577651749951353808388479809418602590,28383405299353227617075793105840937444418051179178584552648944056410220640,28383324406358028111032467100843767941214520483074583109110398449162823778,20609107192938652969638139998972003,259945322245334287285594212,127827128864247770848819128221234424540484804527199080784340309247741540621176003187615856,265995560126486714467395705,20446778552776890976761374972979330,307100217017585012958996611,232516856023636323454152335234503139334602932852303431848897063760979433531524,31436512846421143693529,168829156453515643348520820358786230493,28383324399767171477301935868185227529386365145791851583491661743155751181,3464769509201966010898449526160094911062989379139720870960546758699278,3464769509202848728329988278142509318950627957229485264694924513552655,3464769509202554489186142027481704516321415097866230466783465261934864,3464769509202701608758065152812106917636021527547857865739194887743761,26714002272551601187090,276877220704646869425498387,247857392611126455057885460,425564321925098646422989077,2169098254481609867387779131670,10142413177600879592720896649570584,35049241881443711800614141754648857,28383418777688488968731464113811835273190678585803764872007403682927651101,33797804233626825140511,28383378339416202339903834267206848595369603515467524117841395230754908448,64313610598335804806897861999521338830714053536033,295005499630151183516182818,270825063713431874027039015,15603482563970166135066126362837461245418358351066948836721191664870408413356508490028,28883300218163141336404689796868397,303466651949645713753876782,28383324327362962258027761992202020703370442218259677930671497005601925423,2047287607698993388079977440638156289026353,2476177510334555939558418131365,308312391463996776758847910,28558900523671824005096063351302567,19797979183146072394007623774644648,1904762705356542815397374048502477635951116467359577461136762709996497694830274988,5709671415985387303434368606771769558005459376,1047159839655917738793526298388352405860162466412973888654743138169837311333358294137143765427,1904759988718402294484734461577911850712730657744262940746093143046690544731204027,28383405299353227617075792375090118778966592117017949592812063414169807300,28640030157253531367405363609250257,257527913382008192785131986,28383324327363765751635675770659927025293687054599581843368810661190478335]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6768491675921302450987855584063293478407523130853734927200439824878170603110688641065981912016794769667121844676485024571905045614682775431818709831756581557281651141993738557188340360775716561705514913742382024144440952388256341882000828219232529474862346364740934878257633732088373273386636649688579530727200118619542482209756612605517212125706356819956131546817641184081936003492313882005706701049461747911341895168308855489599380023030479979568466503095369904908050227545820585029661074781832317201596526992128530361052286886729337068506688695767887375924288902821086713996836932562365396491972843148015338447642702154217163588801799466411738848334902807100055018125258936340510512934086169569694691737335496919694706870260263930020968917774755581483486297897613859192376576237764224971063494739877092832401898994398711644647664106867727372646401575306448589414692971416441668716677841970017841028277103421897574702044645089330474774778057386022880483177057244839492001595666828038499582791939289792685535855115665011993393216877138256304367302499912858434108845043319046538156878925287149215055898494692512211815205897547302581800008289599652114594542298307800258862489322103574386088262689506152618549457246756081418757924334179897729562601679423816554428892412175174623438060904433000819923564423245404571042419143089003237028548693908742492298654071389051917711906244168258706269452034881970545600742949455203347625542817376146262913228652746399010973271378043811175504422351404557143733184545779254967478773507643408046516480784643093177739839698661078055030553844529031436770993876196966388032934867870216983328471585580198265470635559796216341669372199817267447750183761571681438533340419589988979713984841156145197621284217756191756289131666996098102190243998712219424927432281044161172664486877645712006971802877643872138854029222491432858719672183988074834473493276308826615354963025682274158308960263363198178247817573211977000421234649620308361923778700949750543445186379003156328401692506114349476592188513859796369446505301679658180423441125828673059197526016744385076501343312667239575148522659218549965286422802999003011292593664639682197446071075051860711995791815064452602771940318839125447164639843226075181572225162704170253748905787285052418087342232137268078328377238764201629344625390208110663993488319217783425596141058580990348683443855123082985566601795485191407580717682330595738952424199325372148715425379104192859369992982852766541447541811972089523345767519606790901282785406886977998627661612593631333835206089091986076631515863599953376378225722022089142201105295739054026247929076904476401318927348667795891752846809147937875124072644137012282653457187589397021781052092768472251598922616140671486598521609718152405779355580397347914856493873194168218998268055953900682370504673149578269158344838683694867077891212428594100886735665914530859788659137503572039958380063961590165104825396648378950685407694036280209079505638094982753571700389604213902164265300870755245372126815273339102857998598002787246886653236639887099806803827833844635341083771110363049511394364)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [295011108070930515604154927,422944491019293103487337637893145499712211851583555973859408521976,3723878398533872721526152506106,15603897566436495464943741237943655335759868877393345551248542538183061814445957327612,3464743175103006685701907659138193377881645460129843619733488528173821,295005647204103772118821630,45096733577921269714946753825721259446527845519398595829002723492596967409539327094381602269050485706595978324738,424347721449246442880379654,147561671156641343425593460808686709513,33797804220431612357386,273244834823031467629718283,28559841361732000181847616044051212,147561914545556587245638548175702141710,257528946796050267701947152,256321348637542010306767633,1881894954818214500703236729619,127825732793311341861586341727055569680554875326608269378276744971444422829275006519651097,2416730996874286876269943761690,232514868253270478946198766075857415543161032267309725094070246926797708897051,232516745784360092994474156574912227238786256025147515461169153620546593663772,29856974723800339592255804840258333,328834907061401578908134176,28382569432401035133758293169386327309761683997826577694687486754240867105,308310177638429583765121827,2367221851732320216593109101353,2297828300170289037179321854763,2525678185025909017308501945132,85080409535713575534448358878604602158,307093872112330767941446448,1742414542923642459203027280057408068430641,2476164204180808097877741120306,232516966707735206220011784946634870499953992202858055038249992134490388867891,290168910637725959495101237,23041778053987071111786897221495607,252573766245130196340539482967005637434,2069085621009077349988403161043228683053883,302259497341767516307958588,2327604149306007803070068763453,80426164161791442316270599013317651263,20528274684314352480884928457845569,8578341580469270379216873276711988871001630046944928073703509056805318489189892410937273610054475,276877220794718876200479572,15603764203806538789893965383407462496436845328909691193401334898897687829831280929625,425574947808184233476795226,23319422840687685446492,2476164204180808097878546819933,1350402616338675437877422097699664854395745,11240904201946239534567874542024647284098214756,232516635167753226155988474819130058202713818860054156009212496460479567145830,8631865044590599860111704033701527007841442046348542913385,696978714916436845672630346131976739400554,15603912438489803563454268249113720954393137434211192288116438692321799267425964698476,167499928616218483984151032373395237742,252571494337839955330280902384207965039,1219710258334838891068355997659837873007474,469073844055673703655156595,22717170333585490824870647099403125,19472975300166533287449279930706808,1904777181686832578229852742203935777321321000103895907902633317332350194724809594,14686098824923804072133376976300925,37634745028551598254975,15254224195458713541794656292776832,220049883060782391560121217,287759176754980183470484445,3464761277058913738619222294796305044187834860043012164630704259247070,257528799168006098885651423,220050180136232610547772385,232516192889765614541956774125036619131180705595019057777134256017148035902462,127826886186269857597956013142837554735174382008048250310639581927072867294444565495196671]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5529685167540787599088085048983252596182158644224369433032327677844679701192611184253182324900365393413488113067992611241678334362884297864334600930293203995108033631696019622146617876509660928269731428452666022256297234414479821253236972225205579917615793637571279231553963669556123913064572927625705892404939737274481104694813844484697520290608002278545401915642374294701284012279343871154089252550269584767482491584143202904688066799182148497960225290288179378865653330842050428604573341648550964019393920530888826209507120777771095173216271921744632749321030151450080932086360964440312254242867733226659025455064257760084355868760701724383369168695981648072575085416749229430619203574551490444900911279910427645347866473974545840209268443800544441007731009722189134382073120059224173640070290760456786896193645329089712642354396164616144436963150439196921008838386988312733762847121750768863107626359521699932540017068973045519623634991914552722177798871850147636350865776395544070397946971356675881508963469661585791440105374121264798735044346823154891594355383145614860836987596967897370704889444941886116107535539266536062899076651060047059699519278722516040362184773448584299840232877077204930189265911243332815539996549874135110651528461295937875614689227214192415691681484447182463597352805629675278770918366588820002357563696278191932803045490776469297806879624577757751720701185293631005659355352495984645302132884584763235943732462706678492134728016123958255920060600878612791745042394604259965461371189449466179032728079040664438094261710382363567507609939931267898487388455925672802403872112710605274158744834146237564943250959373977574348714485636322327880070408410040722003086913625756123408352595526403945540124785630837674822007615331591267989705858535564142382043354344025251406555978511899795788443029903396234901616557422445751109932416188889860105259946869082301896894635726745242198437167417060723906963472700310410100835285404061148383184444794015698058145015312877339514004612656525781237989335819688433255084618495678816769489298270990574225263249425506357285577466470398380817585673484541442753618394765826325381987911124699379982037387259461726891220434392960314148347914480227681805193307465316321028743748253444180772337535154075631186956365206947201658911867147072527554022210580187984215883908881037040841426913116615613287826048185784061131227847832627401313982943230639632159828065454900888169702167728231998877060067862475579766503383813897914043281799905790013976813379540541881700197071522203653177200242241654960889358206633082239052038314058319342857992427363301680519446047745131150672595751918076668331087937009883461845191655945489708921617929599137865911893653795544591567094055987406022952277087313624192377714198027873458738488576071873883670754266488421868906529932398082069383816236436346599971627211004923245736426772115863248570515961745326616311283754473836777087525635538088849698140444235543979119100477554160076673433409268749043943887707196865395625112175692447347684578126447656567790297418427149467127435023909423607932244336146731780646)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [422944491019293103487293020066534260849128620672910153189881195614,16772011610451488073078474793501454906436496480,308310915688428879440489570,2047298245255517245697725011632884347087972,304684728399063645894782054,2228535090779595582482363755891,28383324406349189829189399384878756183236459314860350891659672403726740933,3464769509202554489186142027389145051953508081890960454194802667204038,10142403245058523408724233443061197,37931099981977053539790,26859630445771010321871,2693836112304666820140830272979,42090599087664287467318390088093877878491836772355888908745294225972123786082436275594243450562654527301106249186,56521017217875724666361704930723928445606099579739551716446961691142716991067165947917096932904314264920107757055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1782258911141107341617991544764677345745521833853917336454420495966099525967530521201437200241944155014786194708987450172413511877361159837576417214535433081672317332065782181418022816318477464575882882645540334742201343911708092260882674851889636624932514149384370793381546302584948047143900352653181344383013066114556787186893547031102409083190221095379531610648646132160318677893823022408043197540649047488516383427041030610882255187694218762490535147834887798464575901699890286971448983869430514894305438376470086650990896767565614799267805645040313105327829428866044423041164590769593707542571564381715900083215990845624856817928741226865162355867318321247931484221989632585709195794443707596359530599372960236706444404565202982332474809372118448729565188655468844698184856487075998551757931423178341854258440737812079120138778211307900104680623026249311085233070465428234749763077442792524901965796838520322329434465522853114702012624910472769517908310088065810823788590649603311827394017331355257249370682076551023258585477401256661095762386369963364646745543641313017967874983083329915627286345646434496492048047443208038377443859631766204819552403739063049834088750124708573725740431269469770558982104760386029974675026450573822490769953325335967479353590843589720905542653652433229866992487984237809052758825562561745649265922713387041931917353381067323142420472801203497795531621525715878414052728613440392913882248771343302162003103886011126593696612879002933424631722414393952217490574786011281182112225473300732137800186609736563565472281485453031484632723215780192991147864675276980091524811184240119561735012254852561022373578809800342920046784050302202604353471268094994008605432528771122962423305105034047725853827145995688675034409444286979122731660850197577640829655897018771880198067520581859961847045157414650363392145153043014188733331092633532555925026686351398903344159435360278033611781306013918869393500172192836268000591392493923216417808123319993846383112523381102545459441888341613177644843352701513310513358267286240438511753449219965166590871905850791768998788762570924459118056931235571859653009160945073120755769004234853852767019991399993699205983694642251186102281192571360956289604134853312143695832547702177567438864818775364481761191204334450669520330070058137628593199070055984690775342764313757295951838159990348675316415838130843962686813647087380833770511747827279404364794156876768245316815711883607444724676390262775773872828674908787522909271646870971221238579658507440045697047445312873241240116858459930996501801456854073332315538070351239857751172857504288166666072768644714886980737599969856740622837970204031908453524819598965640441053653790526821182792964050660622734195179565967299576347094292303243546564422881650375026833288191111711476268925173943983422912208225002890163302449615443366117)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [212686865038518680231740483573186866773,422944491019293103486713200691372464647448691997821295790725705302,28383418779326561314998329056938923154784988562369325519207855582813793879,459410260233473144847773272,28383391819379894041755888829888242823894213379895147340902322552831913610,28383324401420108687069126777257385526700705467873128450862994579618967196,304684285785520988619189917,3464761270430220761231068388611702394309736065663957215500989331582622,3464761270430049103766808695592259413091713501768393526625755707911839,304677644146914148392283808,37192960029470448070305,34535439787401395220130,34535655960183509003939,290170534095339424681733796,3464761270430049103765347104751947716051017250792804153012653751447205,28383324388248639576053492111866414862964360845244515028740742994100924070,28383324327363966618891207413871957066692015543532985108478090186622676647,3464769509202848728329988278049949854582720941254215252106261918822056,167502525477800362327216208232658153131,42959934023694899062097682545047494618728408125147607897055246894510517936,2169098254481609845396737535666,35421856179289668890291,37192905966481294405300,28383378339416202830332339263600642908104744436385164648392570507409403574,1904772656901428810660518448721454103815825253181643663704185603019031313585712824,1904777181465477886747848564391897310198224637344856490874818651419946941749833401,27449926251735428279994,28383324388248639698656132920594254019213868626682014484023026825600872123,28383378339416202339903834266493202953664770684929829970127959388110892732,232516193065013496405583363356811946727786749306888986391191010508428771503805,160191284663678515975019053803954941630,1904772656238861151494391679569610209797887500123485919404773482499497446362492607,34977837320018503052992,290166990302589734903623361,195471103006913983052674904942359407287402648682649924419346380848431900398852799453900540,232516856212360880812017196253661528258881938791414283182888147656138101272433,20528215254728510756178784722497397,28383405276322793390384481534584674202579137853455992089904570321565822838,1904772652152892512810515287834918864674617988573846006903562576907297226794905465,1904772652152892512810515287834918864228499618822429876861392286662115893300047738,43291217848340846123894550826436791840449063380233440630420888576896970619,43843357556084091226889331295418953876645152098007071554833890514800914300,42959934023694899062097682545047494618731410149569262075773087414154604413,43732929614535442206290375201622521469406258912624920757088700596711501695,44285069322278687309285155670604683505602347630398551681501702534615445376,42959934023694899062097682545047494618731734707741837462910497883645980545,1904772652152892512810515287834918864406992704661362435476384841857354764164968322,1531978881332397784644719976812074013392394340262783714229539502199474444596639710737366691716,671993696360606993957560566450972250797269426575282153918648833932133449117378396912000456798336851259270,15603897566436495464943741237943655339779890573218075762014733821765916472118103420807,304676167236186241732947848,304676167236186241733865353,212688812456887237235283544189514461066,210377886208024209373015947,92451130218840630637493399833571052298086536097676,19269063531213303847430681785424591628792672142,30830530399284500837718460707811215,1047161832106100551411281590825774022775916181075277620262330130181914019801052502242335043476,1742394604503705669748898067961323786776469,1904772654361586145167357863451836027284120940078097916847249232102923123993522111,232516413907416620571039099542291853135079125751848214142810984935818343133122,3464761274447639416698362383394974939544360582374116333937414407892965,256319135064132406046863335,307100955878227849151524840,37340443892466804994026,1904778086644069703711857232111133604081760953361950813562777555837336281974353919]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7789577817865763966487500627264937851856892456969596141055906713490497492676480711824119401619115622473437956711046461279294507959475043181821773719510000039453369011524339315447626862345718340492840925981112210959658072305095524730066573774254798393630680071056894303299309169787722710599136901705263107824482614038056471078039734575334424383977524180039926985549806302192897342974058777253358650267619503247367636816398118153598548773821720850593855618574939973890730259983221320139459087948734189866956565725088602039886900747454335626810409955149780411214486185254547987486271892726224580283081068512879087808766684804648321307751401930631740308250450864055548072577576818532515495307266123561993558546928477740744230279595128124779819359089031233860145073557858055375315888295880315983981485133734354978401954318830959662459842652925601401686125535519516499843352196986563610981728539166400932759396760067682804653353001089056564528936780319136006225388765510667681202144273592340170141560263735128036105529820254251691326610756962373786871810705848688476288400198752319903471735563862812865849057306211176000670887808110058580540781799724869776991634263315866011079840564013015562735605131696350059568560490280243950804542647599062373210357063193265651100235073481746319376308619210374352568209809640096957032987855669123709535514867081979181237640699866531499974673226157015182368957095384759101987114407870362992151602140015215639372820936087815368256040092229078527261947251272750850594953678756209594694902788223538707645500181779953544088398051349719915507641833403136649178594571197955085242735358108091623517307546109396900466770583651107549214093253885855499492546517664123702815170780099385850748145881190762578753257564931191431680568726563717451522456849918165469030343209951803964570574926653878568372357148464393835262829095140322614215649570913656508301353719714843728138235966687038640386683637486426434316531077406034643805651425077069107418255811299814667998105809503696792947244640544348359445021688620568343012688993089439546162772032910773819397054473365725823718990447436608778273194981918583577303615597008150298842049645548304459267922295814658468419689825275140910118221535412808544410086440811339812910668345719209751673328511098707013526571630789423048400041145638638191818159448547224208534349207714825475779443432398698429815372374023851670348274813880800961200234520677270762422081369984478749796654652087677745716156118923754954929558971728711237662864791213335223081716142138923314943353583773974814680480475878708370176036681007769047342017023784845628222655766889087018493100501017661940942222267458366864752485650567906937605625384126080496169955382699412338196799516428153831136019959959030688719395757431669477085187460273514317074714940447812103331177875176252721769407187962141190331981308836495835290211693274073166214911494663221517555524564978725431922318909990258771364382594199512100057769291359527613743801366951883519842278143650053293374846597730615849463808225718744207181525336963109502031899262766487648035423162513447882772095467446688109362675756)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3464771155711914077448878204002427646006457903555894368215791498604655,25962752021863400093065534578929779,232516856279793667413609300733448585878630665083399608163434571001516289470603,3464771154706204543100071553148899699182622209482036721273229053702293,127827129101399015974579309245704621527945898260897294200587657251603174790536446375407793,30506011840787271437119665581371570,2436561008569273250905637695668,3464731655767538335415502019614329069125126666793941966602538962563253,3464731655767538335415502019614329067421354674785489063319583861780666,28383405299353227617075787259700561865562185704496256293838987652305432769,302267762221753456221335746,422944491019293103486713200691372464647448691997911394171552182467,287759176754973586400719044,276876482852898336198144197,284125610047548080298373318,3486190280671449630952771203272,2505892905800091855576773013705,1862087913304042560185091043530,2505867515848834523959157993675,127827129205189437191987898937834244143837605444643703467417081039240050438201227772604621,127827129227422427589250286564684358554620112575847344295183356483463032572891380224798926,80427462354872499639150111715442340047,249914336579042632531460572692985196752,1372178029771351357195844559624349263769810,1904730134745193087287202555970936496644244213393059372805744141404504405769629918,2387036148129485328607315800487,30505942512520507894598563736072619,1238076662218841188254977274285,3464761270430049103764250666291734700753540505048289115211357689393584,127826279117076898932864254543830807498286692914060244738263510058685893535917319673262514,15603801260892824483690479929993930499999757276643406493299424180466406894053557711288,1904772652152892512810515287834918862890340566053050677460107388089493380921438649,1742394607262351060333068038635331593449916,14273849069193560466680124964324765845597106624,8631865044590599947235289782936822128240643346144261091777,305895129976414305964143042,212686865157380271538707378892490715587,8578333406461278116196567436424351085407163077908274867244989736825208619542293133054018839163345,28383324327362962258027761992202020706033441964767626206228156726486282712,28383324327362962258057696834291789125340489994543257369966019749975339481,28383324361920566806042751577166015365157859881021794575557461439094370781,1881896165367455693405659705822,2416750341606096287780224250336,19311171596153290128352622249685475,280504588423245939216593381,3464761278063789508592291944108258227686566172007997262123468533445096,308312538155138272394719723,298637147551892069748486638,270826244305052593585828335,36454819997761696739826,8578333433816363312294302401165870191361131759189518961531675157717722590218535684274161611354620,1047157851820203526560416329879137720687952519334555623848455567789631586165673106447367320062,2416735834053088657105302467071]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 135006985784984810710672449561120339972844655712960259267813488353651263778060211881635379481311083524569884902281805959564033528231331871809730737365502865180385329524964491811546783097443824229157800472523301485603967724676966470524168590983387440455105896423792209283983598855400652009091698654493162791717879285329864843757822717592194706583362198528915881233670268101794896083380809248581980981529442023019597684479324770760631540643666728552869879913028367827238347032918260145153892849877673431003269025247440109038385606742989246406858138728611090894570354843605026862310164966936096496693112313640123223550261370920860791416691674582309481316444790930452642341564628963464482311824125446870657116743287544895711111034616843248513345008859553060313078844807332139282310660573535269746953817627923984298816138585490983946038778540990711956583566162071540748297912624493217193871198955880043052501609115604749580575481560495393462002922351911436811262842824076077520875984215434372629455256804811498113385445025381830033950581518068110724633756055812961931771994871236904914877973005527727787456863717648427414479844911519343561861442206910854102041302798430832495358484147270499792911223852794678680273995023311716255527352653223570765391013080466965077127079226320011817189409643572995192939688791573402505808543568437334067191192206518349789715876737320095931442312857919428589545359128505025687568188662691136873768722827540224461696647311966267901742028311166631313303530815615356338474363437376894318565952016878101284307551259745961048426110556969071687354100548047170964639626262251589872814184595194007673042795260738858861138323895875479977822800468252598952899038682568242524767218082018470548922044389402756454464361887885242250873026742402756961140616291367744979811522884617250435603473793087162935145288262881181231928431726724870915722177762615997623353628912114904253765389543960299191943374597289487215154502781957607075946197385776869525138366600869600307709464688500308909581511283639330032981001883992412260648137749922716328621643925466300234643337242322702341386776318979268563786390793262653393363288475457543746488998155842356539242452354509945780299039345728689661975523281324295966879645324960498213446642973202180695231964922938131766283084056392755484925287487970353104053448466063517055197081989443480718898722012325855150191723478702772479095604020382458758554327217463339500950275867192039817012820016510799522980358360215393457806990251455436803122672538054768957737518215963878923548492461578832929186342234155986639637356050799681081489440551398756687777030270772843498322504231324089060535140396968441476090550802910833767861430935257597345691141803474641453151841578858918196821393752241721742432190469656332842570885063775725160199073575460955247223627270899298120746294268220641845712938834627933203132952372013429458016159309772218572567310744897412616262384585248078246274601877385773549337916998258490977576550058865975383081074349438405111284670958930525)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [298638475717465376837382659,2525689066096335495486969786917,304676168137035910117044794,1047159841841731501637095595416389555038928741766817083609559012285644299871322230233471300161,3733781919438181311915377472078,1904772658226564109243302335081401864685346902022038682417404691386474469673316947,81850871814030353944750232668832822773970356548180,249909630307245490656401560242137870933,75532390372369889012480133142817939150605557559537530993291862,289508606417670509675716909979966705673590286206806558586228712618014297469689,232516193321165900838997143182648917460966227070663616647191412526932468609797,1904776276840212115563850825324478359111869637089124842095301024503989472343274280,19428593694909443601707431994101819680339798546511603914034699343851810677531077423915,6057143811623087472835917292269267275507864081583008592695,3464761277862382760748717120356853312552334533397904066023406642836296,670533304233448453341886200589560337124163455085720430,15603949491956592657558859964283340240447651747035365613409381635809677325150637175680,232516635356509049908443969813432472863065838642156037042593770941471748174745,275662538906157580147471259,80427462394501088006189737850704802716,232516966707735217267833447849928345720679574253962584321927946287015363785639,1904778990717613674294907985481551773072616383104644549496252818778750963250279367,1904778990717613674294907985481551773072616383104644549452731194034647141060621300,220046931581730598031209461,575684125634504311996796612811260395394419781917319444677950005635675891112417357641587672863789210711039]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 41944490707390536248446059222732048553268370274097533424679814124327753018110794057281736118753472929678975697980892786965062849552543371283900948603434620023036909203704491517693752565300436681573308952235187464203853224543861509698139851211446694605747203229071851260378768206521164703128350320496643097869073251887673557029449810316200000407087651260397166387179643782710943186644317002543773614442796413520183866362204007391882811165115241016900060384755988867347456345124307073343665518024076422602604935920370974170592373110060582530397104548416989082627801015087868284326145557953033806398593937924996508813718385601646897071909796936187967879766258101264440227038723077649333012042916924255770589045475011020366908211456760452609919741878356532091187789536344356447910465591500142188892539276435679112821249234585269901144155310165328780735241461985133793632002432247926475790067351569071148492819634139458637618635874031844857639872034278936530931759498310223529371340380385844185157641488074704939321206892480918456149421562971285630192876836842699849537704483854710544397134724561648216459624077163600531093511266980682536271822922358303529554244420620497050700639242777348999787505068322035120990157019274402675328665114188512718602534329781129473106850218572639775875236105720009985452634945820378557709571338425865859239351932225753591388331003544397463427451377411263871900535314286987020727454066064024159213311278367970416380188028420400747369541442289980724489421621458584776297613831895437349126443561436600115435012650040107872804497599217945169014750932000107772402137831257308470659672762868443025238504883706852729900634287410233680947575571220411978440728392298088290909051957534506100441134447382087349747164147454614257577856400704365602639623733551425384844599446347319489046811739053193869046402191031387606415527246943917905531854980358094746378500693253145698329826515728523778972495788439728219392386672689518502210912790741222054354140452914815757912329532616340652959967086567836867647766044791871711229448570697871934373607887585347699949246190012755217471041790811337349089497923381146603037837974135322502150056427114497339995722267114647796087695663088125469601489153683916821493352164965802490946365275713683524520384029321428198998428499305558084209539138446200329547447727292696807792678258600422942747197350844781761394053394418445322963709483238682697560258972152079280660640144793142248950514978462559389037600892409866471086504970783232589198709438123779302456092567930551442772516036223059508194492419006878699894224843423465521871596991493658577118732507845200124426670279490038972545132049632703404008055006668677255422261576345281991818821536387361174686011287577803322875629223403668281931802387501217715381728078015122042807170337886533765181106462822785186402341958620343252959072513389341863203255915337728133409781709622756265717599613304839513048656)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [220049292764972032854340627,1157176695314553223270060433759182754676316577337535377033087068389416723286498868868096898119,3464761270430049103766808695592259414714355855362239748204122757575756,3464771155711913966698476334784994854513493427507722016126433665922125,3464761281477993360331444972717325636329830395079129924210542985000031,28383324381666621346768664289091009596552259011496649324824987402427446371,28383324396481385450774723885309386047419755062295099733167556061536629863,30505942510099851485480014347809920,3464769509202995847901911403396688470074944171095316751585938059998376,3464761281477993372304432742390540017509002435601442973504151554536630,70273941133789988678548482986418749720068117534157563704946390464790054187914261025045137767204304241,28383324417867721607835197216500331612814295194270053280195981663938721240,28383324417874350472470053283675244819465969854612106553766412066088728029,127827129271889303733970002066818288102690579241219219170865232987630749703125297796134368,28383324417871739198148132424477489131065915465383007973901515027731363311,8578349730603136484877557229301639391141538085773497495072973891694446500663132446789893513721338,4715997637963632859735789084583528370175927539065872845161007444633895910307677618425804532001026777106888191]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1795598785150638744045502853494195628420344082638004755844944665082062378083563190899796642587387349187637170435546777466543444460027866631382532006240885664967291530177160325093904153328792052888104995850917654911229981604990392076986032107657208720425227434099307122318268681652574215680324757664759636821956774253327086741174556596650546469874524719869699190053475317386433444261955021033518465315509107872668119114936052562525718019084795326082629068380322558355469922602259974247102155745332202897323379124342387305035707331639592779430829797703185039440048907634561346386743244079263772885253107142291697972660040833748722588376160161199416013017494806927019535282123625310422721406080462584399658570336060033152819473239482280191263135876688104546690435178299186265605588925261557969191163979058698257663791718805665757175849200259217790203701428447240106930150208594908297139102372378659014553903271407856490653322584522037818555812858591472903790849728624472785438090700105242359613122917016437323991856327172644267946914226299042180599311857324681907036861518483483412159252379293545367195236521833104119423741410713909892640982533421623536596672640569852076462640121419615143874869116860896009431911846993093270333793662572739358372116628163707496472748010488729936982833806707750803149393734124981757093135328866161618377712952543166187418604247782087394000700200141100433188227297240078399967376740993265045250010720209428152397016975057587397872904897064566508016740923381077590457350728521870582798003396814902165422746623990849117851575902406111669401206794774444956995395751388420230476214120255353644249735805062669492182705361397737512359742954870655098992055471359511908622927064394221883138558465657002171294102517423679156311235140774106656658029335077249194825046701287855860974941439113654783867419349540516865437131269322209219840526332554194627607619432786701045654112822367860714586212152240319077069044178826607255093630668361606941386822131531035990360938082657459699393049258010506173496180230681411112102994948518026850817393125130224573577800326894941843052732690203155086375667796207027038624424286210353007627280424942205314008109119486710633158194042016914617498101010872353848818593680865187434940342591949053071963866953905331394360143271202731341642899604444333094249792380098415464439034111888663489824410696771944997696319810630813651746644664956241860630203462388459809930788240600984969877396692936583554005308846801551972766559039927603523488002696918787278355787930991304668644364640402531783370395985199806530902268113285020808353565240564591857374959683142717176010202333544839205531556206976566642870759288755030840776925807227604943617980468281851624391178068051751147005529659467939132320632634942022578862989883889321440675316947934093985019644351970551013173808267012973623692511168795844458841)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [422944492367919111368584591396157914591043742315722083577537410613,3464761278867356622409023911780930913991471242668640855340084093695542,3464769509202529969257488173167411318401073719256721514913226042553946,422944491019293103486713200691372464647448691997821286991679731551,28383391819388934220802252284260054507456045056472456484299006434635331424,232516966640333701480303861041998238043832698165954229909328100303994954364771,28383391819379894164358534389076386022258298157789348162436462656598325123,422945496728716701891361010519985002635275106156392491032435767182,3464772800212110514262892338179164044138052270082964127450308795086737,127827129227420618117498875495128111502758410472443384683020767030654960921763483187328922,15603897613483547707673484359389821128466739850488639574127325954792559379010328377246,2525689059306906763283541833631,27452034184856035375010,30831520825069258791831487177471908,304684727138066730312480678,220050179884031031414601639,28383324408002930606055438325703099622971134945704169070030352053298968488,28383324408003734442954323321637552680477907428732249073432744632169445290,15603949491958028787036865068116816804645851062056757621691825665923846009074526107566,1904772657012396018614424977357969294568853006343667060658780127662343980082706353,15416493386689754228425211498805170,422944492196279610791605022923808869933465774085118697874868058038,422945697595972234265145453265246545280663285869660715754869143480,15603897613482332905950054268935458714525625915446595387311550724725374980045457504188,159656362785107948627342645396367482382413673945244327950171343173730043095742596948735941,422945697595972234265145453265246545280600421431856821061412632550,28383324361920566658914192879357607419328256586201394883547761372925179889,459410703171459715525687284,28383324394838090138995298189089462148679845829042599710569988551837923317,307094018911444297101326326,422945697595972234265145453265246545320282202830071343068339943422,15603897601718002055216554968289190459795109969397529989113194871009684991962405320703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1763574565412330719515717183202827175644354684611251812925284848556844163842906507633699921574312451431498572489500216121501339130293700327049376391179410354908444769952287501935550582274087512841813835692172456085527618765820543750129372724544270997973320203171264302190357323574273559062951346873141598701028096717348521797397644862790838476951956848951428822348102269723417344973658368657305572289072304296754940590262239399047307155898780916282609050101883277005095000768300720421138744542687553770933695308955576959397308254790513448911290225651333598380571580508923486181220122018519216701729156444160194782379179154517717282497112998210636379583438058077603736673271090436541324731782893175612189871752747933286742481208438413374131299451871282034542296748063785121619283338938072038174046228757670441151655097052872980609545490223222904368590275259629091785308566566068897773074430733310120414104155188218805960569187438192575221455271714195091859827855629313947240489818672299631835499622629892255965970958995102487505748969212354574932715727484811464984944461009735613335362957134789320585550692955156438878778433984106593493064405263656625916655751847011202642875002650287314816229283887773571268716615578499815678644729245977063992132608232831305751313308881915944288133688128893222839821140162002331076760282743723324118848607432638589925376588439418302470535519664742533325092556279486654334826717573768316710706268314023714811557613931289792226620840456015144130328383558763331371037749288409617165972108677048437294439515996693489445755925681972319783823603033253885269247565643599696480531890291326438309575490390569481277413408642542101789642111035178764114324411536331953384587440151248717768820969430430610359769386882890912307156766162313903586659229323899314537810435066022466548390781662564940849295003189996449895473914888233943167205048417821762906694173949955964962072923921050548052188111790050304207591800585935435870192216486148771428179379748499074761413282242489657771410266002173214863026326638577309334688120545998612298435431984859170982747463135439693696661311724952968560738866355852476471429741257838828329332316745275495312289507416051558304027561753834063848623514516469875758304591731011160726329504148936692821854354457333251109706213759210944187915143790461185702432418185870139681522800998789223363115968716310230181291440694294553399139667835834892641415948116292436065120619363577788221998253833969042164934127450143805890751918114535812508242746232135126697859366261507777450496741145220997045001234600050097885366345228322438898918585355055564743222634065153141415099935182041829846626166985895242156451580662607773081467788060955777439694470455526062052409323914316965690740569053567951338045434579152294810044649044840873018917256013342805355202684086985760790370099186826335904868015383796702981538408008758314118049736787407239033958152949205392)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [26861594224124881778689,422944491019293103486579374424829671764057080471097637827823548419,3464761274648506672230736435468457936929659394383008487655018951784455,8564509849893042432369527083070680216254625805,20852704092984830128202724128307214,3464761270430049103762789164654390504987421916852884434579190193240128,232516192889757386818155751086353988960469786863719548539425633427236861163587,310731423892980938812471364,28383203076723793385692960603683989940146013843617315527547724542279333957,310731128745075759459645511,28383418779336002198607993894078840850745255064740697960091379193818822729,3464772801216471287904518489754177411863998424750697485081847111006283,3464772800211571051883610920440575232444780484394748917970638023342156,28383391819388933632246138898775306046000586278203621336053278556724049997,167502525418376822147102688461461043281,28383378339410578056748927800528806086341576893119571059574901190591166547,307086197492080202976639061,15603897613482995473545036878927035855419461577398954743063517611664511695527399569495,3464772801216471287904518489754177411863998424750697485081847111006296,232516856279793657570868577358304688932245817565263309530485430035901999528025,3464772801216471287904518489754177411863998424750697485081847111006299,28383203076724395987459557725037318175930641779593261353670393089592571996,3464772800211571051883610920440575232444780484394748917970638023342180,1904772656570643794398273187243090935851754037038808463270173353406315330127444071,28383418779332989189775008286598575825469135444331825844753288889061259759,1904778990717303582250081221704216847665106839090785697726085991001082873374489087]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 98856526705573930976532332107120723371938312633209454315546876469994676306595984693267746982836080516297605596725328971805849699434749948710440249503043259325026428963717392441446727639335850599551868303448114144621736841509507927369349335657289995014367045141041958158652713513219499980439774412244566034505792053423496271853970964870799862925878693258124877112619909755120564267980828815651685651520348213501358022157084783750458371804940612502311858841320412605013729136388434871692538860848996074053835085388371737037313157889662660125589971449741404038877748215641588901641843448889232118817373655957269919076618604098191906086548192367110985136263001501045604969334986044907459602539710174888884905991174998366632102204065690956130927077456079302272800592586305346075570016124320604903331314136207647165414502298862898326123774806862166538354506120019567904181978056679509993865513837049443658255558454146218761401746917821316431793405850569801434029303969835868837673672452758473221259717103930515015249732778038243946625287391646654813722330313221969020870318884242373257068383152782845353118496657378415944832578788062178198424119907207493878011119243773420136602681052391706412795860640889443351678401834647474067124509691945243971998967785061350774118877557539044447832933953389760803578636480092847782395092520735405190821537067680573522204061565688876231145086398161966669060588059269756326126520372489162987292554197067100989096707912032584794480925034065507160769379802750367791784057064822860295460888369012472743873252095846552391750762523746922039535150303099293620697009616686114527175806383003227236966976505867762158489840790980810970055893063625213646059012526736659414795519433249259042556912077404381695265759820903402207885265893422057941208486676754307470692854608217324652562226904519921995485362846715207654652145785895861507853104588437290677866630236893710881353559661867868038104739751341235857295525438626746637906712722865782640564027788958494826406752974815733950996182152482162586505655367026127196649739393262617876272999650856129553013724170823424557040928674841177067159694038986153972269237827961084955862241803179674019468394643936561360129723723295538797494770087306995491252724759477604636741860970877606540485039027874330476377297391562497880767276516804659877576455739324776286713751954741353362028652457495488991809874176671219419056220446459121153874837568819023872402918497377323908335136359483042199387852727641700228189015109315348774220938793901779127977140912444573221389812672343661232632210842111718302689275650277126322983186184081021870657386323250283014093184606342667428675332708476040010576873677169433324999966518906674563988924895260412950636357528914848209047410313034113878460617095987482653303144516274293256312268908044432187875836360658729023612040416933506766777179074892475784529572312778382647828419836752575429651941204178447267583535310006078422999916666689029018450392377770223167055141931358)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [127827432836142127738478557833094104218113762860692781155510291892435755706544180591245990,422944491019305076474482857569539466202747083571421655195662072573,1904774467589114369890637639576178223764610424432383228677181644357436575163792127,26043812393671330495384355800759047,51629113476070829378069513338042791171948293631807460190632766,3723869935610359491758892268351,25962752021863400093072133259574081,308313424445622903939513154,15701113137995406329452856517298895974487309125,22828264260833782061177260011588162796316695962798900026424163278262387671604352957264,3464761270430049103762058235288204671091155603219232011250305644542809,28383418787565332790513815468066221357989874630089840141704520993594063706,232516193590732456415020839348433923780463329320546635139125725264166563789660,51628966188878552671717920006271052813409264159890293822241633,20528066689833652420308614611876706,422944491019293103486579374424829427820542280166509261123165797221,3464761277661515505216342934478899123983088875278216485810339715136358,3464761276858046483086847796707918077812467959935857856750146525510503,3464761270430147186478963569209667307132904108617086199362863844211560,3464761274447639416698362383394974939300605213908781969569566956632937,422944491019293103487114614104946015863996334926728957499055979370,3464761270430049103768635171203714116335163502968838152470131916061547,51628966188878552671701583792093436013249790113435931114388332,28383324327362962258045720924321542838433223736086732778448170799697148781,422944491509721608483686814379269401770093409900974361519722511214,51628966188878552671799587774332078044640474065673918192991087,1904772652153000364121943412326547404178576476860828614053961898337903849801431920,28383324327362962258075652477854079730194140562858126420897228897727200113,422944491019293103486579374424829752893695495077779333617097292658,422945295861461169517576567774723459989949790881018268183599954803,3464761274447639416698362383394974939625490197818837168914092849412980,232516193388578935762010590075040033777637496467023876535865591397442256812940,3464761277862382775714859975658478272044916317169959761246261240314878,3464772800210761879272256964854916142808712377311251306517447431863295]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 91167207097598774349208615219249629254620252508697433568517512177390651209202317530390441182739101869404958788340699864437377705455410161561797821144322745989961972660793734721635754111684635051687917050601385999629864752975544304502458492518541102541766449719265224329750133310624102296969148190136427152600470748841218267395399535432492905581755939749790821232784662469475280605080607787650200775736091163772208425823073391302319956200834238236974892384187134146959075372834708329295006699649889100629333844472707878643828105114828716936056989436324824082122934358149819117116322640691352001666181863639813299736671885120477621158326224002460311238677170060401949392525605206289554625051650516867202438089926848055994166872610228069165377956827363146800459670424659409331462451520545434503274149801668074689308661290290434519951534449602922425634440589743195865566888847012338006731101599260039019126896132906673601967949865603368001283689348096628689166202424342363083076924081650311730642953088679115899636149962709087775814540404411221170364382584012542207183060750216243639425033728794742800325870519082032242960015326059841032723524707412453464219964819664120590348305269161325991623055394737555767952138732241332607329156567262499149610504639571714494364796109020670321976030246289385850113130403762961604298553680479842716486729133801125193127816224034047695025413452696755983962093083276492687329575004633138457725821719983585966814931089677958187119494835309233654449430585142449412454374192424652892900241353910022616845372206961763249209234237896462284034643167388130239466059755166507533705213047639195952874572541952983487508605879070628081095362812686024691433393896240651501480112130924970341140192736497658493685701467110806832473061896685678349371295437674431352296321530145964315808416445782505728927699083711513277972524376950903289240656768624058086197067372290921324045122875039016847022095813765046664453930738331091142619725242153672378282633547434590615991581255457707922399721231896224243742533908243716616380495477018627852257448922271185961305893153848112718386531538892105565240741896478565383954259935150298110632099182084266122277547638485501771166189923695289022674719592360109304029739447363313219519429059884640278277038621050841358553198756632206395599653914879188261176841829624660652732232828621128903009121547116802049484172260425922309871522767732071754683581290882689594713217092215489658730711871100993522310811551032733796779774367828749050749249832152725285806224599767268427078440704540530481012221844218435881676892331558740589034902939552695786032304491140428610912942319914169080770576983685924491014049214422933652353300802526143894573547953568279139573651473014712782333233037466995590502853855261061209766942617402331827387719158937383414479077720262150503730013831681624976955190670301797285748432007349234317818774734465150838094482908807822732547510253672383028954083067754195168839765377586396734304105305425118265785382996660)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6302364036728338949182322240245780763336156013105169480944]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 241 s22 15360 (Replay.Compact.unpack 241 15360 2507015644828964428661928375687211640142542968835475840885363392963884087972743264427101261225994004572210304079392330049150621865421655112014972205364569488734259697201073490741670135134899485022087249031558273774028402562888235305085764912874557991453681715856957428064080339062843758392494094183915215290807003804576633942873569711524948699271297256284922772596038305906858882532587223226618004490029577477257291024072174445243340679177654056922126215533145591128405074066375355302695450093149644878478964670450113297250042209259727945946358639236093329970979451998110345509448571114207846407085168402013325306058802878050517087377912468326382515744629587150123338059550462989637129567069996128404070437227781268610207926702490460120507079235214734995090713297915525942621426653873238290099761235244585399471883984685320216940704172990806758199509355820576967298325991494983980360361608748273534129429631056320250430287902339109415965281304636374741493443195867260308064678084520150381470190750452205765710112331151390639757958550257498211962903838999935329894359581756598079495917461710904672210424353796643025417330333000310917642775438833406082516671793778934734881815311168653710657564355885218137865882864749784699710133713504365935049532390257663091834951479381307326707450880104600618820923515146197392628204726848562804437491770075019480478)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886294931786769479033885622696978772936685195886592 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15600
  rw [show get s23 15600 = 232036491323215657241801590886294931786769479033885622696978772936685195886592 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (232036491323215657241801590886294931786769479033885622696978772936685195886592 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=63 ∨ i=65 ∨ i=121 ∨ i=126 ∨ i=152 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886294931786769479033885622696978772936685195886592 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886294931786769479033885622696978772936685195886592 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886294931786769479033885622696978772936685195886592 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 ∨ i.val=121 ∨ i.val=126 ∨ i.val=152 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
