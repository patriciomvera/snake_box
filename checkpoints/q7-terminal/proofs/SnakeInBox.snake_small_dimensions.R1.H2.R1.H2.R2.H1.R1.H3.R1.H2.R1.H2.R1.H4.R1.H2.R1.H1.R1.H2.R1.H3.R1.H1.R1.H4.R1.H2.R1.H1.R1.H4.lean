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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 92918464454789) (leaf 110512261177481)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42334217805837)))) (.fork (.fork (leaf 112709673787525) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 96217938927759)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 116008477155459) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 46731190542357) (leaf 46731190509573)))) (.fork (.fork (leaf 117110136283283) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 118208171532435)))))) (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 84628054252200188107210772)) (.fork (leaf 1269787) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043618171440365453450) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 105014032031895) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749213)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 123705863954577) (.fork (leaf 8265006124671490523280) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125906229436549) (leaf 96218610196643)) (.fork (leaf 127005338443943) (.fork (leaf 8486322024707295297670) (leaf 128105521160359))))) (.fork (.fork (.fork (leaf 128105521225897) (leaf 128105521160329)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 102816082665643) (leaf 102815948431523)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913991695749628042) (leaf 1417261))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130304812916909) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 97318524510351) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (.fork (leaf 8855301943827497320592) (leaf 133603213615283)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 1482805) (leaf 101716973740181))) (.fork (.fork (leaf 103915996995733) (leaf 103916265447573)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 9150449853405433495704))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))) (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (leaf 68723570860077))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 68723570745373) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 9298023808194401632412) (leaf 1564735)))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 69823350956087)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548590) (.fork (leaf 96718788228420168508112928) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (leaf 70)) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))) (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 69521130762156212991049862) (leaf 57729796874311))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 74)) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 114912724082885)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 117112149942421) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (leaf 1761367)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 122610379350219) (.fork (leaf 138003542139083) (leaf 120410684874907)))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811344028) (leaf 9298154428528259072156)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 1843297))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 141302345474265) (leaf 141302345474257))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (.fork (leaf 8302034753247350751392) (leaf 133606166798563)))))) (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 130307766132963) (leaf 130307497681093))) (.fork (.fork (leaf 130307766132933) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 135805324288199) (leaf 131407143297191)))) (.fork (.fork (leaf 135805189808295) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 66528037642313)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 1925227) (.fork (leaf 138004616011979) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 132507057873125) (.fork (leaf 139104127639781) (leaf 130307900350637)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 9298240007368015970476) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347121)) (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 8255365235))) (.fork (.fork (leaf 7986896979) (leaf 8255332435)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 75566940623010503428030642)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 9372063017957162926262)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768189) (.fork (leaf 141304224719037) (leaf 141304224653533))))) (.fork (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 141304358985951) (leaf 141304358985919)) (.fork (leaf 141304358953183) (.fork (leaf 141304358953151) (leaf 141304358756543)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926620958785) (leaf 141304359002353)) (.fork (leaf 141304359002337) (.fork (leaf 141304358904033) (leaf 141304224686305)))))) (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (.fork (leaf 3187075) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3522841) (.fork (leaf 3391773) (leaf 3490077)))) (.fork (.fork (leaf 3522845) (leaf 3178789)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3440941)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3178845)) (.fork (leaf 3162463) (.fork (leaf 3490145) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 11275395112) (leaf 11543830572))) (.fork (.fork (leaf 12214919222) (leaf 12483354682)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16912539772)) (.fork (leaf 10201686040) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12483387450) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 16107266160) (leaf 16912572540))) (.fork (.fork (leaf 94567664025616) (leaf 100065222246416)) (.fork (leaf 131951059927056) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 102264782405656) (leaf 10201194520)))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 138548666662936)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100066161770526) (leaf 131951999451166)) (.fork (leaf 94569274638376) (leaf 100066832859176))) (.fork (.fork (leaf 102265856147496) (leaf 13892911144)) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 138549740404776) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 102266124582956) (leaf 116559775957036)))) (.fork (.fork (leaf 123156845821996) (leaf 131952938975276)) (.fork (leaf 138550008840236) (.fork (leaf 100067235512366) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 102266795671606) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 138550948364346) (leaf 14227767375)))) (.fork (.fork (leaf 16107823216) (leaf 123159530176596)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 138554572243056)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 0 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,310099059052554,327691245096971,327692318838797,433245435105294,433247582588943,332092513292304,340888606314513,464033908625426,94567933251603,376077810765844,57720213526,62015180823,53959954456,230919187501082,459649822396443,477242008440860,442056560644126,512428528144415,512430675628064,398961164933269543421546530,58794086435,63089053732,55033827365,63089512486,63086891047,34536232497912903700521,459650896138282,486039175204907,521223547293740,450852653797421,521227842523182,486039173369903,521223545458736,21745864754,32174977212080062009395,490440443531316,543217001664565,477245765029942,472846644777015,543216462696505,490441517404218,552014168559675,481642737930300,543221297156157,525628572143678,552018464051264,521231599505473,525629647851586,516831405510723,31947657284,33021399109,33021464646,31946543175,67385331785,67385397324,66311000141,66310475854,66309427279,67384741968,67384217681,67383169106,60941766739,60940718164,302267762492004626020765781,274910391472214,266113224183895,266113223659608,274909317206105,274909316681818,556418657849435,556418656276573,538822176313438,538822175264863,538817880297568,279308438048865,266113760596066,266113759547491,560817240772709,279309511921766,274910928015463,274910927491176,274910926442601,560818852565099,556420267085934,560818315169903,560818314645616,560818313597041,552017925607538,552013630640243,25962752060549764190503218990452853,3723878398533908715133967536247,33945864616760112255098,35421892403824187412605,2416744297419774144179768430718,295012731564574974149791872,2525699939344351588941450088578,27451673835331179581573,23909610725211147210886,36780085384,38390698122,40538181772,44833149070,11543089296,37853958290,38390829204,41612054678,45907021976,411265941475481,398071264546970,398071264022683,31289353326164871090332,394124871286943072905269405,33945864629959086248094,472847183614111,481643276636320,468448598134945,481643813507234,472846644646051,481642737668260,508035851194533,516831944216742,503637265715367,2525699939344351588937154498728,37635807919851809476783,93181881081063554290827707446968378520659747344562,257527913381994995692802230,3464769509202554552046058244547548359263845886306044341093498841108843,110876397932,114094936429,473913975381508598435877230,2476177510334555939557612818799,2525699944067294602927847313776,295012731600610359648588146,2060145022143449308805405741427,2476152119350389026202514690420,2476152119350389026210031047029,116241895798,116243075447,2416744296976998214624686018937,20852832866560408377498278493196666,291386101679666085457367420,2416750342639168027681126224253,102286266750,113023684991,1862087914042038434918423728513,3819501137640591747,2198811231504886504404969623940,113022505349,27747218134252147839367,3723877189608053071708579172745,111948763530,37192671763905632932236,111950074253,2228539926482603772240298643854,284125610047548079492993424,2357267556681259363553881133457,1733320387077744279796490441108,34536232493505190302102,303472555520285030690853271,302266581756288516842918296,30830530399284500837764638853992857,308312391481982579375968666,111946928539,115170382236,30830520495764186554687255288385951,101210689952,3733781910583005487027845075361,114097164706,2545513032866859723422497837477,27585315141253940271372237661835688,3723878398533908688737902825901,30830530399284500837764638585557422,3763492480676610742045980365231,102283252144,3773352469772257303688145932721,272041074794409189417456052,2060145021257735339904967283125,3763492480381408725488492253622,213351479155282403686396023352931914174,162184964378319173067663356096038965695,3723878398533818651929728487874,302259497341767517918794179,305892030166741407243735493,249922448552422044946299815446302036425,37339633152170875228619,30551087085885147025868,19148902413385763214680613261283789,295005647150053978173772238,116241764815,305893801864919384413311441,34831632655246777520595,276877368242553078756577751,3723874771756071478709736739290,10385831803401509767735200621302251,285340734711801393967174125,30830530401702795198825277953577454,2377056458551455663814051926514,454574999821002989960434164,35420667275173707649526,26861378024972473799160,23909718829193849737722,33059484033738884518396,23909772878986988360189,32321614270791040504319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 14770063575022347518920016038729939306267329385278325196436511545917850123559725925144573387816106496254741042729948656071406097966616586536802195401309807247289486547785108042891570183765008222806850033098888672943978694885308237321286796333235856636177572779793070480404984203973219194513546838926206581958945745514068568310526965675337384568158411481665277682600271750875301646386545722935066012101131073010464753893950131313925541578743892032401342271307290851462454884058148976206085764764831109216010687239463112903308541533085828632457202339657061218384657428876735374233581121678661049551700509771819424426449994201130910589287252435435728409811950082239844654843060699706310763864850116212048860379442571328083478077762494409115881693269808421867242127235005321312307723905638521886457069280901448749973835246526492022501470933191355873792573540652295284858918465613831589907346688562455332675309772543653539111835172896839686201683410642008051993547638286644561148677098057175832011050178818191239847244189481082124288833314472793944945163391616723676176380251645957623922765558387709978544435990727574296655122577051852682961896817997279246268912470984572606500288443198824846651794002154841657466197625573900312667887502715329299549435303583846407710753115467844137703539054002347577400118641036885135231404265319271683432708752126741605976730913786192649094018023684133223408859490650703411047050496087570148100270640212441616629541344218038959957099611191455086425689943010839928973192468252226643455336437810941840978867893510171029262222151807400609128913559985037341787378603655154705693909458475393975714252395894881599789393554621972348273221669918031370534691891148945965689311848569252900265415568276728268603054066870765051767720980359700359594597204987084531122849869963902865765141418185867611122041479863780796940698903462541225229497576383726482326246055080799019360351122271269829686748787882965219034903722931715519234431473861538255267833479535772502773527684152226906411472803438953953663232923925285683465819767118128291830177063285678994593002780241041031692238354660309951787912588330401665342413925753853252585766593016470605180834291456034192726626793273883651956394712921495288289510287833649041118271018880449533275457001804656856223871986550834653853101918970529188893830973207442929191947386277452279579158527272006860424362656202580671604281413536388362252245185918230660097866546600729141050893267908706704429034078117859678717242263706550283617784018843256331662357529213983691662199451613212056869510675144307388689356262331346746188685860459426806618027494101399090840931851782643047277665695704229543467318603476616112406711526367847691031507967642334711466369418691538777780731219581915069072343705109181936168167785084264961817113052868803941678608286239960571451555956726074043925046055293401669380195271607616999863138399444478372686286814405522246882497664803140092509846924663006551642524653306592621259682328554068134860587348081096628979802109183691767491754200544798589875040412095593237149003560566043314304838088526029068119965041670812844461321661209172493236500639167947176005318527244859112112766962441638170587934050805904846952169437552798613435126713692066509525132996773028526199102975864228804921227611621116666556564902284897589616060652581402410976961580858074339173174233667816152933642118217161521696052503976508958951699259667941476273694657445998626699970649098540318289272257300517498277543467743058585074095861437129530348010853084209664891941683745117769876761730837053104151914554040523130556715566683398633766290911770169826663198186415961316363765199987262196202865992397615457918394840904152825010890837454117304660843034178079683652263232552278841749718638456811537867657881584642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37191986873674107359745,3763492480381300700669818606082,24339961183164980600127593654915587,37191554706249824997893,3763492480676610709047746138630,470287197922664710911758856,459410703171527897864081930,33060384698677232177678,51227280873334923593808060960689021847337414029046985504297490,20690504207054356540355246704005651,18661936430518818157567948206608916,148890493642899186700418069123662058005,160190878817406362739896959088065483288,30108185147923100733978,32174472685761461817883,34535655966782998516252,33945288098829181194781,34535439789602838221342,31584104809011551474208,30107896891158669955617,30108185147923906335266,285340291935891636538872356,360275538129070279925764645,308303831273901293110202919,272040779628476411782599208,406213243949297436000260649,1238086331854510674207962862122,3763491271455481050856539722283,493257378863210619048628780,475123491568991181428036142,109799903791,18986494603094205673280786397106736,18986494603094205529165598321250865,18986494603094205276964019188503090,18986494603094205817395974472962611,18986494603094205421079207264358964,18986494603094205457108004283322933,18986494603094205961511162548818486,18986494603094205168741288152601144,155537363788547735679421301368913596985,155537363788552572563291380603024118331,155537363788547735384273396189560705596,30255578934535570723389,34682797512225863111230,1802651071545352136923186958913,32470161148247404024387,1361289658968427483037304310840872335807047,9817716331555491812103613364081226,2505892906980683557664488034892,295011403236843491831714392,19797969280834683930489893802906202,1306833841325191054290886445948966844764770,4169536812676645587701587546723,27452034081501942354533,1306842482524108239716125168009110086750853,50825546242527152752443521261669533953784646804228826183209611,20528027078161834563482740957778575,24795342688717003559569,3464771155109312343789985072630448759471545600794204111042879848157852,92450728767280868168899821302966934490409881309861,170825595388028443832807280296320996010,2228556856904981247975163073203,167500983806671164854429396569808573110,28383405302655486450497592120723023289210549692611708315208066974667248320,249922448552422044946299815446302200525,35569448322215824233177,127827554252947892067360872586864820329079142227215364375614199508513829344364958736880466,416362875554422200234983399446401152904477689525774169510250517335,1388511583707351899764328698997666984760204,93181881091957907674447622463083922626300694467474,32764840560311006368660,30587141450182345047163192283665301,6253330184732954813484798745237211370262124828982129955736,51227280873332365832100137763593647769404817846538931498095517,140912934751939354509438509300819399583,763345969816039967648339361556690635169064903210144674,28162495489788612888106103647495906374756990277592845028327950264089678756,15603949495577525615913018745415722872786022494513975356117340139771101900723071488954,1047163324622274332316265125492821714506229215765173739140992950980867051854126318548092359623,38633507705364408312271457163288256743864414294613809611115944074455022160040774895581332710677713406060770792433,92450862310412541722004032031422384376851740726260,1377629194593401299046642941715206915134454,51227280885311199430003842405842211889093923090066062429885434,50222552157070838757719637601935525944629962874249430855029759]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9132607814724581343414645564475930674439740819472633714534989466980202876748133607212183839290511119218567965685690063961495887775391192095722464424429141818727342158638796104254742761544122233550079462194589346163589072744942322653741448691599480688157589041266291057621789681084879228112702605543806878483394564005744901053862589771865703967844728941944726295824139383587085870549238139199001061590348356450449056096023931979517080545907053375060015252446829013886913117092304981359653341028192124195730566983570968286600019998887028958913903270647821826771643209958753370269595299392274110343789616461414625845639498253246835396040541267361825826168065452378236237859325232755542395210616880657910009069731222656404997533670428073186550967233560271808672702835162599899662478618738438300910508580575127616055932831125927619232767008494349257939466821444427146020874178275981306216946064672933123486847683753719124577496274691602837363537012081116659684044981642935344020029290769083841962165186386939806758849628877193947805209830422786924953405673256387454231211563061648093228104975490261857993985471025720683648363323053881581511302776835969418259621194940684217881051027127335779848562917953139761916008198319995974933947199211589256737447057174717278711084002830796423926730486989106214553289487038960023759587222691522018033917018113639921397636615127131947517373469777131802135886373554971172135622039135057335780172659746317888250020179986161696334925848276464097241365487670494002673199971482079361866414671625499590141207446128787255759570301042453880419628997028826510672546321804611651257833928058078706036613192914981950819107878993414860576823862132209970357614302319791382753965459033662472106707231305254405425141701059703540273084929333081809649054005700262411995512243397064354707255069830429833973945209212771591974607375202284099653708588116423159569668525376870227066156911793558255995131515259095299557087620265931349969305836065669743878444215654206342732536768155324953124306772403009324137900053420208121644526577107788981975382956893253773521806064148666994914773645028312547983943771850268419978202231335346526411019898703993486857237087524464916598776613254814934462324207244534888263373046562804664418429447840232347744279137187152258382136620038632680956333487371301285969255766144185948198431487237749423163600065299389230292824471814186576445091734287334691403171575097452511084241344328006671339321661719484656769422925640307983671348311694703847292657258222766177515366705435099573128109589569488611802284257253222009298287191815152159259008143737142322760434634298401766170962781915725601040610206604956446792198271101424324457323517483080985642756947209724058978595734234030645482095021695634703367135917147422105425329713278939282427232371284694127264346791257389267371377973371405673824721158029351712012174061943608975597965204126145769326835525320939702164312429201576095533604266267800066378970026290737928315707386598720700760325818635720891874366656976524800895691698832746655737543271237607422540869006784320158601989094496594724336318944947605493098717519256881767073775978834388422837032328779541608587731790577908389169748905936404962478348829700632305594119928298688943261806016150119358606345982)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [757359659109565261720811783523936424928968812668097662,2476152119350389026202514461823,8578357881233840219018663044058909775531339601293232902350179067961983910004001441614994996171921,30506962616218127946426125511300243,2476148492572930182314990343316,1904778086644096694927330312277423320700982563689831462330822110306678795390653613,1274169396045881842470768485652516334179502,419653483228870525880994187362462342097621026844980593941788202179,3437804626021731990549133418228724464706094678424014290745363401774281,51227231839461734116332298262019328869338504199479064824616144,230707163106274792131920411150314376104383775030908469077204880490347674703063,1047163324440119480899013199614811880039532347808199957854611625079214765327568046372574696675,2416739461273719756116578145508,1904772657233211400900821665790866787689572664814600905181687341416012383882483039,149556000215379099283080621590143014241,396613205133434363937375957358166107643083405906068415881773290859,1802636564730466508168839009644,2476144861072528324441068770670,1252388666512469639149032702776937323402641,34240472021809630516649,162184964378319165392880931968048698797,1047162827116912722029178112849348461314976234131546653059776315249234844674783685134359893438,8578361954808469621934655149460634632265656072851632927290849026921066537193466227201784550495690,308312981777803941783770572,4463111961712270208119817993653634665422296138084474852821,1328616569487780460454708082011866397218263,51227280873335654478447539132474123285204707822328398116525529,26043881732822558899625518589285850,6253330182540390070823773549742785672819418070238722233822,1388518230334891141754245783858850551535073,51227280873334923593808060958417352340722355908743877818815970,1747849758632296131444870512373289914373609,14273685736316462681779745488830456742849025515,4314011120628918653112863376111548085108064665470897718330570264974835,6253330184733356259576115373071088782925647989028115617276,28162495494727537040704875686996553134297654279271885586291607957745407487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20925523199629472055931238482549667214937439519574409505855066091486911268284572283639116098931391370274453444997988405480769337086705624112103685175356141100640369832499485476481048340142793334670708831455169581982607668674666309765799561908481410643617078485598251695541832671088286130200668828015655670651131700571538566615271162963880593614869676250389792443534846763624389241955352824876212003371909205777665184788179900634056305677474248655383310001484008350357922058073389093030129581035405134987901370634894318109183657954139254415233308677999766139551878773958522661492924339384655250664921939297433628171939588529135354827386728674561589230221667953086896230196428363502941798160920491668699040464365927893421484915991713279824953976807501674260337294099700946249807330404906708150255094173994984713330633766156945040868603831317838851379167394485862086447708958833736557394128722084437202729233804332569941850225184043869784213771176785878686703612847463478521916070460761707476724548124244134846210257153584670848858996954269311481767478011029240647790381678914702866133564505506207606798178489885435971519621501975823448706379504556787196838636099335349597442784246348680685077659235990366222855805099492903704369644353010677878966625218863785742071717940759362586355084279359580740761703106165220095129778712705185459133115158195891059609796798433143112230448698563274108507691180630593900277448453093644931520404997576907311973499812562652239187981045325698099672724886802614302195053867247131255834098384948184004208608086727258997166109686439531715229673062317349085902357960435751356116811825323199432743947368441871921417665667347729250183737612782713990795819254030733032709912084504056682088782179416264865254360365611099074519491819589583466321062739877627435682830844306034644272620284631525168109452903822476108452604556956911611982964477258495339729632795285574717737712925597045636847574458604394303634660196643931349306772211699997193626476686558312932853872254417827739690213339795424510520063258099564994339571032868191752108273279322869132883799371944516173705037510604489667753423540801544137185736302594546013000366126422132048623252559742512061205750852666060682551891822919098980751212149533679203617662583780331587242524218234673200363295255772050936689048787306573565524138555642310837508738911066002455124778947595289197081514008127345851430448293820054346850331273801117281099510803518814347019082614773965668859236074240488725102225774314321119455112393633299543985667132084958432672693461393025961786486562839234299065278227470203258671664469298991360358377284180031771826131800708456615067254352600864835129096063357643732450123243965660435216338325488502603611742447167633097894413420893990465119295008466685132502654751207813773481774490527205958033111016841939305580739808800669441272267537836423426003398239675926714644205160322688355588820212292179343525245236164079501440418201696)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34240327906621554660867,220051213280179667255105084,140911798837940957806422006276757034558,8073784541903786372922437686621256150699382335,1399390648697895536910222235091439189989091,140912934652878762299965747326587148005,6179770397675488742607846323060050417842005842370404259561,93181881048394453224384286016665691069276506527516,15603912438489141494567279501040893193576801233861807833334982370671986762295813249014,85508105373588640415113589378197648809708113336312,232515972694485142169612106461223034356096744351351977758897439944298012317695]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 39768393059197892819223333995751771131104835380060530035216788908029383119229900718435438464881185417328505849477124272821046778791494382250468269354340688583025572361905623186352332333039099697407259882875033973753116137166460244306650099295703616476983161168032128102020347421071325918278167353859626036951824359797661691707476095915077487290817475854679023334047642143216729455308453831528377302525002995238233321466144010045349137399787820257732961879342809538711680587688198705950481015898061046678971021704895926118942440534256645589100288811858118914488943511462679713376056725096731475448704150334121655789882158069213138678385194000363196458857671880040367455546880399013747674665310096955866913735294962131444789513539282926359714667139796803562439009957757687676371436910377956693023104003710813265485767841856908322820134375893182133161044350210752656462919107258284232767746904536340488909439264770964729570443830193594131637757296959290743552436632467176066999153000021675903225125385265246093406032931063492985669872123243015581069593186354373652633191075615328068559712284869058951802689976656935416175849492923178344846299851508123902986996206837566989816685077157717396047267070797613800478421438482487389497358051021831113891202836517863646328178666732091934988591784647796987317475509002688555224462356817067214116767803004156366692103175967444831374880566559977238745655753540455789448344969396628572045730033616380867012762329379591718842753104557948463391005463946811376974784207105442393724835368795404492507448677229720240122308823944928970347918100217580365729034483311982605435598586160646788215523586347443945419146408467251016923626572519641065958128960845894588920164931849370571064776613726078218138442304551348985968451208208755541587048782810525148975068327277676221182458742712083693808790078628675320595686350207105810793177573376197704321536786193410953763372383960154507168774829979528935659156035991240242490857968608904907309916509397446491815246114056886849060312175191954228502050948801280661986270471646291655305145218932619483132326425723781348889708338299933605929633208048846219165753193532321583159432846427257583974683234258408851235088783511731622048668958546044673312674657247040494445622148179963950755379086264573794361404281203643428480001459087927147207404690019048080315130769379842660594383158162861205211835147842042863562791805345135530821193941990453631498030602528704825869659177955623288846047262943615931565996258129030046473343617660265397644342403530421728434356460510292595352900143585565498120173228088117306429758697562786380540170284535521755251191929444115331565218956483680025517811698807805782414424282093614372851232600740958290573062361926937569398921382276759925373359378420561185126490823700648715861996720260136855662549965449513344387045866204043535764564948147324232332582539497381418762253)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1904774467147335218642329832233415465652196813472881479035850587825233215379970072,8073784541903786511571722086583846939401295908,15603949495577525615919598955717168135659378527370370110033097816038869050710049134722,1889954889638961167904757619962284674812090945399802666158672598771441904767703233,167502525477800362327216208234809530693,232516193509913501086526082249861668419137288185346308797227421467955944135145,302267467019816075650636267,419653483228870525880904929924526379163198072221797086672269056492,50825031282120516117416798934873307613532155638156334366431733,19797899951356042801063194324539895,2545499734240176183113789086201,156867484131134304890619481833165167098,168165922095306089810301841845548095995,169497015993534288092653802839040825855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1749684748360679110478930237903894930555900300619493189421641704061416864306351899118897574002188143504080574323677388057168218631758581426299335732878512619054466719216882625268878899457304594384067157503186244646634725204192071310630419890588948661193167442519172564587330665995762207035534604234935787497248151382999393795617619711460709725765194744641995150455720510877270341839699936289970933643073429894998761426317036173783870892132026514875372254447652746996150991237306684921990245081472410940747873630489250086159745329075592728734606832815971520560310914223084447266072110881799512339415764899588632428311537730863265611551559028968347549748330568744689271241739953921157865460329707880055187265649772343423348256637759201223017890849039660435962133495433221444342430737121518855110669994668128992234824000769393456507458970318028103570264975855964629592151539907932704617434603738164641415181235161015028789737575903389211063715704862243459279570745283557274165827724454498238325056027388968949176149859751395117062141293372058955172567838547102198097074436379088293445159687031769894751258393454635860526357520409774658967338631095703034517721302827394591171472828397531474211801867330740608184234701445917870178616417446935730864565151257124272925109433337142011664903373052454815294287871227415576861399503310166238331139825405140428709906135855241795681766455368866245071284153163134191200476507764480703708964546922987359301322862705295532615314542594491304378440350801054187970087471744361533600043387518942696045501715779393731415857920200897358718598887055426197706018155187843884792046480648607870040570535908936026738602324631216375850254662816583939448072025369519917663218306493107799513862564189573965430882245784820238218342346820724917278243568062084694000720249235858903168945335371197928784277875498816034107508860219117492254927701715501972259214644663009726094788325376966508739390662275319904870776016325786775391715405854825262919272179194066790870606436397576338184186406070809058078354993196383831986574602472521952928660794779207441883353974647186185533766866901171156454990629373093919989497137101139176956091168485853316744499387062702199164530521740396395337266710295973984798035363037831853422415379105187093593556699512142853549329100545336273346194441478761417932871103487294663399970779874490332584258416619789148893236299758814221199917372694820373000393044780226435859647102327546027554654921193052304545442294158503725887521736338378944202976602703560488311381834409321864396422226393665657327746713817286177739010313947825836406763807407508444111311131086939541697658254798589801127237534218451467810127113489774048168451259087531356689233852451461629055786871689165845305434803707753647550999380807055918218458970519957421806962462103570679569950934195227925605503528298511666734694134794406201608655068759843325341188964520579711601)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10884048715315380472135648763509807713941068416,2525624985795799388758018595491,1904772657233211400900821665805834391466714040203914437390572255866081115296930625,1047159842448852583926191871267841573458882926943219707472099200891002648537381325572024474457,28383324403065612925601328400265814043145473332576036213388774001937980301,308312391481982578569747345,220049884177679498268253074,28162495489789014622578265414088409165072921290105793478305224207430917018,169496935319489241342521645074071919517,1388492970459206327470186250015796738792352,1154361419132374390593065335818717022296996,419652679465606255364766034843154602956670387358332945023247260584,1039006725250442168685290507721071241524691187900608461449064568304763570249710561947716328386,155537363788552572563291380603024022492,8578361947844669294909507543958154494211172216981004884271914850632704699825859038650100500831219,419653081298217992662257184482953696281353417495557471756093627391]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 849456840457448493319484699224531671774430035751568518846351439423282772057003491887189983136236915495035715507803915994466059757156332525607237132259445580350284116730308500578366485838544464875020953811890182876122500667149077102627321957125162909783947537497839157822573658376093435004657141468399415102358890276416759478270890829657146058129825764465448613968507099987701184826594195827699544429667543213787227067267239453736820241873292630834127319586021023954273993703635555439095519741731967275228380819612444770862262133774115032960785624498611379718688688309182342064795774183851484233433001696270886054559192055090766432363897023949668548720926848254542186918738504121990990556522566041595752314864127657604936237760327819440149720577551722129659751834922108092673545903729973574783978732713919873419618698790993465898578742559812130386771318174772481637259613615649110232955825494685379321834263592415396660920876275524137915010839009716333281002470360190712960789416009257773807607901124622855540266839113574027229757634508267621242708570609353908399767265872129870688192898780833597495015592161723664599110892030344678105994747458923841779132851518745901213885073564865009985289245349068740491322120462325437592951169312306870820988947560228330121861766693044696598597436820134994531294057148808073655028792176321110426128510775199889935160864061780067344578102377919121425722425379602710992387308363543747507333922860238451214035448833188221961671845564045847962040848364642300715050350018511955291998388676434412174247994902492699279087068748055789562038982053007384932131021415186617625533922305674971401439188170938563318071728081375110961073514280234330198367604870991361071817852403226212463999969284396067416760836341906056339066832562859377221520415845124318448999725540221190505412295545055951482091291465506444642445067432688969815704231645787293299940230228533648265798612839079171351209266900657310808092986190353353417731718631621662398721419546643743785509797154161162348270621397284901412725568984170460047177701104698730466103939207157105648484706014038384299207551741435826494525184793190474275794859383570202489501909796187670955752069135743234066255963994356897036698194486518575082882153315655043917996270132166118663468188990606530484161569827143035464480610687834657970879363432761952784875305260761511658136131517267209132789936420519174868291111339015082597273018189652873836736231258778747170239398076571135999455703085516553046158628770029528388687477405020294440724675249999973539576607618403218500975173878066735212473814436615167031164303689328114055835919602732649040342872862676012980468569683491278706565135418070835454253579612819674062340565779377311204738922725869553414277959260480525054760338483462205646293078588710638548579480922720097792706099374981952717563289806000065153297102706451406571533826430269297388795072571909938646804671643585607838140630367397817186004546023730632803430101741756441832325373)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2228558066273847025726294826196,19148892559436573398894741836930261,1018245814719640580326383838400261893627099,2357267556533577324573147831516,227305653569584767202827491,3763492480381408725489834433768,3763491271455481086042254515439,696981374102783336583550101968689448754416,2387032521352242679496432884978,272040631477986096472169723,295005647204103770776640766,15603927259876784497763844345387757907293492336994205011244778943145552018567865474430,13382069657230765027853973417681252509699939712,37340461887071689809281,160191041225242043215804030804526341508,305895129976440694243204485,264782501767774642820324742,291385954105702490733387145,459410555597559907776634250,264782796915679820830973323,2971186667866548685143282326924,69429669242944700874521540306972389670313927581083,8118456822332903153371197981636610525114178978,37339633152170874707365,51628966284663177774650579341162650350069411408511422274510295,51628966188878552671679789104854860833985432246276709071887840,4463168837875631568585648523216402639060458527154724281851,127827493529710956285051140493837436865772722752604297142975671616354308367721268252745215]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1799190226227635874272355429065399802974049031864850772638930979210941813590751748752958298710824465030465358994051549329350364703252401516109173013893682775123920757497635480524828911492502541715380142889437243937762292440506058146630743623203243068034305397234942991954899518464088366960195580120177486016273502581232084346556912389095425004200026730393667645537337628290105775270853161750265785029210576248279685508902930620977090541339379356449969027793508351229661781495652885183449235065301834855769516749762950997353202548929604809899967440622071327156887378480765540537115499859175368306863610012643356475021299849710508224889577036538994484024938860068195889466627257561852381540465047855809188799498620842550068912152422118020340540411217616302238410824935487351654001637475251154066215059186074541681074884186569965612339375726058399304494573417524047419756723761438661853730909887652955858467881560926559842820358336087093295823866998232497288269615990781418384314233847192412506231530551323800658908588669807352721206564504596599950114633742636465791465907401594140376057668314702671678624115192906720164785782103920305432547845572217016939495868216453556093658642567102528006271656842164967505179246245060543155923102971088771639399526198626438156975746489264572694605232919575866571963575544137496015341164763760016230319113639557632569785939282917917327115015033917603929978970777178738655613346336588121724467498858734235662877203374807585247467861964513216997135905452129347549852811976835533332071638645594710800840272966640722511276616141693700853790562218800873023117627884398132729964017664885407783836781218337535869639033028641488871963101473081116052310530205858350320459427769115869812030048672128201212823394395326873002515394558248355235694646891501554852102765667333080412501036324091642016812073933582832184344718860562028636983625205388095728405629861698497283141752874621998068340900367412682605103374561897648858232086466500826871199342999209604105406125164146102355020001849821764950373470285460984073899814837342156273553530139232808334054100611016560916076116769569140071469719615410844538036120490761397187937266931010671795794250700008310146372578240087501717058235296176636909553488912833113179268418393117180500315903792520758446410972049678804534733083918588427550898523795837497583413362478319696616699091536792469250768302088415597564426823662253948125481272065993206272056689331771125240139471616677966593725660096099847079505275813922285336882947130351331093318188316347173735308850352397612720714532231813211179334104209361376580317747004270063126938466834732109572658340986259154821473832623489881044139319897577111553066370600362016455766779181447860942988069168010597415908801370544134695651199175898269444472172128807655533054456743638529275380926590457580455992723100274698878194414286780929378875126107417898942901883176764437093246192780899809289354293599406643525822970039251975715026314847992559367388661105277895214818254327291015958247500991038953429407106053142383709741712714776884)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302364036728338949182322240255684283650439055304362467225]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 410 s7 7680 (Replay.Compact.unpack 410 7680 10626665765782200798663352668388293515333509398360403044775502239224200611535583890534495627513059042102870288330921090621821174618153980568179290218136798061189049402150917876440958951013131790989192990715402791807141063434150910929958868471446507705569011187205113976712081201912240299270924436504304715536159485030008015807067596350764137830967551983899007558329276289432541833583696236256142023648908336735412999947593408777979593418119233273717485761512152400415867096049175736092608041013581076694546222856133716712123483680933408276102569524269899095126364372986444337237098338107082656421533744841300090206316885553560547234098146915983684430001756389638685459996234835125445636993630445193435803001801625906267170038756882386016433111861802211786539143417635544260026080471330108724404738374646020074960401456161883725494357802376433640253595929497340565444724183107456115506529059875233099399422577309301407381117525411498147490897201831078269270379305490840078295432714814091682614055826524850018341085338225876945924377768887359270048387072184196660258107070367813318263472029059715136594574908277648129747129356961320403935370259073315856816865975229025446849411589043184507660674040915522061050396111846877545204343153461663039616532922604612957173511848987912364907816724853252307312630871812902400516102286839218148913237565046136656942685599592407819361306787472759882870244240762735303068851664649409543242154032922097202048123781546372794584940916589270989107318807917333683023144367582327673397203468879624692572790956919159422323058302080082790347757753747127976390830067086726388236274026625516126884796009612935334253073910441956972193484703899325742336399515181701257680609569910624521810602994463052814477777895282739286826215518186639441450378477031107751721951461631169745173998024124547900195708563366431968556464217129889086465976342246355960104100379965546807733779186099615459978909150813451764915237447781973963893986854804855237136929590461897467768604373770631001695206429742365149630033510730792115412484808421072788378775651580489359887347196880650333331425340194657313641602269945468051499290120870430132979246415124681293338018690328874017080274698763498886136216330140094704439427911064612377753112)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886294931786854549625615857312844616588543137939456 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 8089
  rw [show get s8 8089 = 232036491323215657241801590886294931786854549625615857312844616588543137939456 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have bit12 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (232036491323215657241801590886294931786854549625615857312844616588543137939456 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=63 ∨ i=65 ∨ i=121 ∨ i=127 ∨ i=152 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886294931786854549625615857312844616588543137939456 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886294931786854549625615857312844616588543137939456 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886294931786854549625615857312844616588543137939456 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 ∨ i.val=121 ∨ i.val=127 ∨ i.val=152 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
