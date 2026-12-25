import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))))
def RootsLLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLL
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))))
def RootsLLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRL
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892)))) (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558))) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))))))
def RootsLLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLL
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 6346382602072256233604))))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 26939175854093) (.fork (leaf 44531361898509) (leaf 18143082831881))) (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 44532435656719))))) (.fork (.fork (.fork (leaf 44533509398543) (leaf 18143082815497)) (.fork (leaf 26939175837705) (.fork (leaf 44531361882121) (leaf 26940249612301)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (leaf 44532435656713) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))))))
def RootsLLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRL
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 88520417992845) (leaf 97316511015053))) (.fork (leaf 114908697059469) (.fork (leaf 88520417992841) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 114908697059465) (.fork (leaf 97317584773263) (leaf 114909770817679))) (.fork (leaf 114910844559503) (.fork (leaf 88520417976457) (leaf 97316510998665)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 97317584773261) (leaf 114909770817677))) (.fork (leaf 114910844559501) (.fork (leaf 97317584773257) (leaf 114909770817673))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 114910844690577)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 28038955950083) (leaf 45631141994499)) (.fork (leaf 14844950634499) (.fork (leaf 28039090167811) (leaf 45631276212227)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 82814444134824463330082835))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043))))))
def RootsLLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLL
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 98416425328771) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 15944596496403) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 46732801122323) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 83418980840616371656237060))) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))))
def RootsLLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRL
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))) (.fork (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 47830433718291) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (leaf 47830836371475) (.fork (leaf 47832446984211) (leaf 47832447049751))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84023517546408279848181766) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)))) (.fork (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 48929945346069))))))
def RootsLLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLL
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 31338296188951)) (.fork (leaf 48930482233367) (.fork (leaf 31337759301641) (leaf 48929945346057)))) (.fork (.fork (leaf 48932092846103) (.fork (leaf 18143619751945) (leaf 31338296188949))) (.fork (leaf 48930482233365) (.fork (leaf 31337759285257) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48930482233353)) (.fork (leaf 48932092911641) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 101715631349911)))) (.fork (.fork (leaf 119307817394327) (.fork (leaf 101715094462601) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 88520954912905) (leaf 101715631349909))))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 101715631349897)))) (.fork (.fork (leaf 119307817394313) (.fork (leaf 119309428072601) (leaf 119309428007049))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))) (.fork (leaf 50029725442067) (.fork (leaf 50031738724379) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50029859659795) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (leaf 85231410240267290920763402) (.fork (leaf 85232590831888008332066826) (leaf 85232590957989897477251082)))) (.fork (.fork (leaf 85232590957988797898440714) (.fork (leaf 85232590957989897410068490) (leaf 87421711769747))) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (leaf 8043618172539944263818) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))))) (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 33537319477275) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))
def RootsLLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLL
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18143888187405) (leaf 33537319477269)) (.fork (leaf 51129505521685) (.fork (leaf 51129505521677) (leaf 51131384602653)))) (.fork (.fork (leaf 33537050976269) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (leaf 51131384569869) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 88521223348365) (leaf 103914654638229)))) (.fork (.fork (leaf 121506840682645) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (leaf 121508719763613) (.fork (leaf 103914386137229) (leaf 121506572181645))))) (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))))
def RootsLLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRL
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 18144022421519) (.fork (leaf 34636831121431) (leaf 52229017165847)))) (.fork (.fork (leaf 52229017165839) (.fork (leaf 52231030448159) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 34636696838159) (.fork (leaf 52228882882575) (leaf 52231030431767)))) (.fork (.fork (leaf 52231030431759) (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494))) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 88521357582479) (.fork (leaf 105014166282391) (leaf 122606352326807))) (.fork (leaf 105014166282383) (.fork (leaf 122606352326799) (leaf 122608365609119))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 105014031999119) (leaf 122606218043535))) (.fork (leaf 122608365592727) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))))
def RootsLLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLL
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 18144022437905))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304))) (.fork (leaf 87046201075363972919787536) (.fork (leaf 87046201075363972785569808) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 106113677910169)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (leaf 123708011454623) (.fork (leaf 88521223381137) (leaf 106113677893785))))))
def RootsLLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRL
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 7084274890716363292816) (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784))))) (.fork (.fork (.fork (leaf 8265006124671624773776) (.fork (leaf 8265006124671624741008) (leaf 8265006124671490523280))) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (leaf 28040029822979) (.fork (leaf 54428308889603) (leaf 23642117529603))) (.fork (leaf 28040164040707) (.fork (leaf 54428443107331) (leaf 28040432476163))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417364983939)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (leaf 124805778268291) (.fork (leaf 98417767637123) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (.fork (leaf 29139809902627) (leaf 55528088969251)))) (.fork (.fork (leaf 29140078338083) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))
def RootsLLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLL
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 95119098552483)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))) (.fork (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 25841275035683) (.fork (leaf 30239321546787) (leaf 56627600613411)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (leaf 30239724199971) (.fork (leaf 56628003266595) (leaf 56628540137507))))))
def RootsLLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRL
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (leaf 127004935774371) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005338427555) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 6715398561535624495238) (.fork (leaf 8486285992611741450374) (leaf 8486322021408760414342))) (.fork (leaf 8486322024707362447494) (.fork (leaf 8486322024707295297670) (leaf 1384489))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26940786663461) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31339370061863)))) (.fork (.fork (leaf 26940786663433) (.fork (leaf 57727649128487) (leaf 31338833174537))) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 31339370061861))))) (.fork (.fork (.fork (leaf 26940786647049) (leaf 57727649128485)) (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 57727112224777)))) (.fork (.fork (leaf 31339370061833) (.fork (leaf 57728186064937) (leaf 57727649128457))) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))
def RootsLLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLL
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (leaf 101716705222823) (.fork (leaf 97318121824393) (leaf 128104984289447))))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 101716705222821) (leaf 97318121808009)))) (.fork (.fork (leaf 128104984289445) (.fork (leaf 101716168319113) (leaf 128105521160357))) (.fork (leaf 128104447385737) (.fork (leaf 101716705222793) (leaf 128105521225897))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58826892337187) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (leaf 58827026554915) (.fork (leaf 58827831894059) (leaf 58827831861283))) (.fork (leaf 90067113590792198824411146) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267570048622602))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 129205167022243) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 33538393350187))) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 33538124898341))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941)))) (.fork (.fork (leaf 33538393350181) (.fork (leaf 26941055082509) (leaf 59926672416805))) (.fork (leaf 33538393350157) (.fork (leaf 59927477755949) (leaf 59926672416781))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 97318390292645))))))
def RootsLRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLL
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915728511147) (leaf 97318390292621)) (.fork (leaf 130304007577771) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (leaf 130303739125901) (.fork (leaf 103915728511141) (leaf 97318390243469))))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (.fork (leaf 130304007577741) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (leaf 34637904994347) (.fork (leaf 26941189349391) (leaf 61026184060971))) (.fork (leaf 34637904994343) (.fork (leaf 26941189316623) (leaf 61026184060967))))) (.fork (.fork (.fork (leaf 61027123601455) (leaf 61026184060943)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))))
def RootsLRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRL
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 97318524510375))) (.fork (leaf 105015240155307) (.fork (leaf 97318524510351) (leaf 131403519221931))))) (.fork (.fork (.fork (leaf 105015240155303) (leaf 97318524477583)) (.fork (leaf 131403519221927) (.fork (leaf 105015240155279) (leaf 131404458762415)))) (.fork (.fork (leaf 131403519221903) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))))))
def RootsLRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLL
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 91880723694654925561987088))))) (.fork (.fork (.fork (leaf 91882494649641645491191848) (leaf 91882494582086001678942224)) (.fork (leaf 91882494649641645491191824) (.fork (leaf 91882494649641645491159056) (leaf 91882494649641645356941328)))) (.fork (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 106114751783081) (leaf 97318524493969))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)))) (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824))) (.fork (leaf 8855301943827363070096) (.fork (leaf 1466419) (leaf 63225610018867))))))
def RootsLRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRL
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225878470707) (leaf 63225610002467)))) (.fork (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (leaf 92484965266054652776169490) (.fork (leaf 133602945179827) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (.fork (leaf 6863008549520194945170) (leaf 1482805))) (.fork (leaf 33538930286643) (.fork (leaf 31339638579237) (leaf 31339638579221))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 33538930286629) (leaf 33538930286613)))) (.fork (.fork (leaf 64325524332597) (.fork (leaf 31339638464533) (leaf 64325255864341))) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (leaf 101716973740197) (.fork (leaf 101716973740181) (leaf 103915996995749))))))
def RootsLRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLL
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 134702859493557)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 134702591025317) (leaf 134702591025301))) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (leaf 34638441930803) (.fork (leaf 31339772796967) (leaf 31339772796951))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638441930791) (leaf 34638441930775)) (.fork (leaf 65425170178103) (.fork (leaf 31339772698647) (leaf 65424767508519)))) (.fork (.fork (leaf 65424767508503) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015777091763) (.fork (leaf 101717107957927) (leaf 101717107957911))))))
def RootsLRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRL
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 135802102669479)))) (.fork (.fork (leaf 135802102669463) (.fork (leaf 105015642841255) (leaf 105015642841239))) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 31339772813353))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))) (.fork (leaf 94300641436780481776877608) (.fork (leaf 94300641436780481776877592) (leaf 94300641405253634983526424))))))
def RootsLRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLL
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024)) (.fork (leaf 9150449853405433594008) (.fork (leaf 9150418326558640242840) (leaf 9150449853405433495704)))) (.fork (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 34638710399027))) (.fork (leaf 34638710399003) (.fork (leaf 67624193466427) (leaf 33539064487963))))) (.fork (.fork (.fork (leaf 33539064422427) (leaf 67624059232299)) (.fork (leaf 67624059232283) (.fork (leaf 34638576115755) (leaf 34638576115739)))) (.fork (.fork (leaf 34638576050203) (.fork (leaf 67624193450027) (leaf 67624193450011))) (.fork (leaf 32439015923739) (.fork (leaf 67623924883483) (leaf 94902964506261946789871642))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))) (.fork (.fork (leaf 105016045559987) (.fork (leaf 105016045559979) (leaf 105016045559963))) (.fork (leaf 138001528627387) (.fork (leaf 103916399648939) (leaf 103916399648923))))) (.fork (.fork (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 138001394393243))) (.fork (leaf 105015911276715) (.fork (leaf 105015911276699) (leaf 105015911211163)))) (.fork (.fork (leaf 138001528610987) (.fork (leaf 138001528610971) (leaf 102816351084699))) (.fork (leaf 138001260044443) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (leaf 68723839311931) (.fork (leaf 33539064504365) (leaf 33539064504349))))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629))))))
def RootsLRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLL
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724)))) (.fork (.fork (leaf 95509714830349899919687708) (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836))) (.fork (leaf 95509714830349899516968988) (.fork (leaf 106115557187765) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 103916399665325) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (leaf 103916399599773) (.fork (leaf 139100906021037) (leaf 139100906021021))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905971869) (.fork (leaf 139100905906333) (leaf 7084401006900703232156))) (.fork (leaf 9298023808194401697964) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412))))) (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))
def RootsLRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRL
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799))))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 96111964126363120197550110)) (.fork (leaf 96114251527134608856825886) (.fork (leaf 96114251527134608588390430) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911309487)))) (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588751483038) (leaf 9371810785588483047582))) (.fork (leaf 9371806279240076607646) (.fork (leaf 1581121) (leaf 35738356260913))))))
def RootsLRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLL
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228145)) (.fork (leaf 35738356228129) (.fork (leaf 35738356162593) (leaf 70922862583857)))) (.fork (.fork (leaf 70922862583841) (.fork (leaf 35738222010417) (leaf 35738222010401))) (.fork (leaf 70922862567481) (.fork (leaf 35738221944865) (leaf 70922862567473))))) (.fork (.fork (.fork (leaf 70922862567457) (leaf 35737953509409)) (.fork (leaf 70922862534705) (.fork (leaf 70922862534689) (leaf 70922862469153)))) (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691421881) (leaf 106115691421873)) (.fork (leaf 106115691421857) (.fork (leaf 141300197744829) (leaf 106115691389105)))) (.fork (.fork (leaf 106115691389089) (.fork (leaf 141300197744825) (leaf 106115691323553))) (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 106115557171377))))) (.fork (.fork (.fork (leaf 106115557171361) (leaf 141300197728441)) (.fork (leaf 106115557105825) (.fork (leaf 141300197728433) (leaf 141300197728417)))) (.fork (.fork (leaf 106115288670369) (.fork (leaf 141300197695665) (leaf 141300197695649))) (.fork (leaf 141300197630113) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))))) (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 5302198343) (leaf 5839069255)))) (.fork (.fork (leaf 6912811079) (.fork (leaf 4899528711) (leaf 5839118407))) (.fork (leaf 6912860231) (.fork (leaf 6912925767) (leaf 5839052807))))))
def RootsLRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLL
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 5302231115)))) (.fork (.fork (leaf 6107537483) (.fork (leaf 7181279307) (leaf 5167996939))) (.fork (leaf 6107553867) (.fork (leaf 7181295691) (leaf 7181393995))))))
def RootsLRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRL
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6107521035) (leaf 7181262859)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163))) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 59928820162635)))) (.fork (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))))
def RootsLRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLL
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672))) (.fork (leaf 8855446076609906933904) (.fork (leaf 1728595) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026216531) (.fork (leaf 63227757748243) (leaf 63228026183699)))) (.fork (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 51133264076883) (leaf 48933972369477)))) (.fork (.fork (leaf 48933972369429) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (leaf 46734814781461) (.fork (leaf 51133264076869) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))) (.fork (leaf 119311307530437) (.fork (leaf 119311307530389) (leaf 121510330785989))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 117112149942421)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 65426915254343))))))
def RootsRLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLL
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641470535)) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 52232641372183)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))))
def RootsRLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRL
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (leaf 51133398278219) (.fork (leaf 67626206978123) (leaf 51133398212635))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232909905995) (leaf 67626341195851)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 67626072629275)))) (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (leaf 138003542139083) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557))))))
def RootsRLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLL
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605853) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 105181121531399715324264476) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)))) (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))))))
def RootsRLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRL
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451415) (.fork (leaf 52232909938719) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 105785658228184424395685918) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 70925010329693) (leaf 53332690051105))) (.fork (leaf 53332690018385) (.fork (leaf 70925010329689) (leaf 53332690018337))))) (.fork (.fork (.fork (leaf 70925010329681) (leaf 53332689952801)) (.fork (leaf 70925010329633) (.fork (leaf 53332555800657) (leaf 70925010313305)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 70925010313297) (leaf 53332555735073))) (.fork (leaf 70925010313249) (.fork (leaf 70925010280529) (leaf 53332287299617))))))
def RootsRLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLL
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70925010280481) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490641) (leaf 123710025113761)))) (.fork (.fork (leaf 141302345490593) (.fork (leaf 123709890961617) (leaf 141302345474265))) (.fork (leaf 123709890961569) (.fork (leaf 141302345474257) (leaf 123709890896033))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 123709622460577) (.fork (leaf 141302345441441) (leaf 141302345375905)))) (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443)))) (.fork (.fork (leaf 63228831621155) (.fork (leaf 63229100056611) (leaf 106993846205060452603936802))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))))
def RootsRLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRL
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 59930430971973) (leaf 59930430971941)) (.fork (leaf 64328477483045) (.fork (leaf 57731139018789) (leaf 59930162274341)))) (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 134706081112293) (leaf 130307766132933))) (.fork (leaf 130307766132901) (.fork (leaf 134705812644037) (leaf 134705812644005))))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 134706081079461) (.fork (leaf 130307497435301) (leaf 134705543946405)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def RootsRLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLL
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482311)) (.fork (leaf 61029942616135) (.fork (leaf 65427989127239) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 56631493189671) (leaf 65428391780423))) (.fork (leaf 61029808136231) (.fork (leaf 65427854647335) (leaf 108203214782563847118798886))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498665) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 1925227))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930565173323)) (.fork (leaf 67627280851019) (.fork (leaf 59930564976683) (leaf 61030076801099)))) (.fork (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 58830516477995))) (.fork (leaf 67627146371115) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 138004750229707)))) (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165))))))
def RootsRLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLL
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 110016824881924623227781164) (leaf 132507057873125))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))))))
def RootsRLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRL
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856929895) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 69826438324327) (leaf 61030076833839))) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 110621361578709332299202606) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)))) (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 62129856913457)))) (.fork (.fork (leaf 70926084202577) (.fork (leaf 70926084202545) (leaf 62129856716849))) (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 62129722695729))))))
def RootsRLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLL
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 70926084186161)) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 70926084153393)))) (.fork (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 132507191877809))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 132507057856689) (.fork (leaf 141303419347153) (leaf 141303419347121)))) (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 141303419314353))) (.fork (leaf 132506789224625) (.fork (leaf 141303419117745) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))) (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (leaf 112434676557187076642734132) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))))))
def RootsRLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLL
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (leaf 113039213253971785714155574) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 9372063017957162926262)))) (.fork (.fork (leaf 2039929) (.fork (leaf 70926621139049) (leaf 70926621139033))) (.fork (leaf 70926621139001) (.fork (leaf 66528440295513) (leaf 66528440295481))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 70926621122665)) (.fork (leaf 66528305946681) (.fork (leaf 70926621024345) (leaf 70926621024313)))) (.fork (.fork (leaf 70926620893241) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def RootsRLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRL
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956283577))))) (.fork (.fork (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641))) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 141303956054201)))) (.fork (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 114248139091603012690067514) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))))))
def RootsRLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLL
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 70926889607229) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 70926889558125))) (.fork (leaf 70926889558109) (.fork (leaf 70926889492573) (leaf 70926889492541))))) (.fork (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 141304224768221))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 141304224719085)))) (.fork (.fork (leaf 141304224719069) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 139104664527069))))) (.fork (.fork (.fork (leaf 139104664527037) (leaf 139104664395965)) (.fork (leaf 139104127525053) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 70927023825007))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023824991) (leaf 70927023792239)) (.fork (leaf 70927023792223) (.fork (leaf 70927023792191) (leaf 70927023726687)))) (.fork (.fork (leaf 70927023595583) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 69826975227999) (leaf 69826975227967))))) (.fork (.fork (.fork (leaf 69826975096895) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 141304358985919) (leaf 141304358953199))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358953183) (leaf 141304358953151)) (.fork (leaf 141304358887647) (.fork (leaf 141304358887615) (leaf 141304358756543)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 140204310388959) (.fork (leaf 140204310388927) (leaf 140204310257855))))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))))))
def RootsRRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLL
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (leaf 70926084087873) (.fork (leaf 116061638510497148659695712) (leaf 116061638510497148659695680))) (.fork (leaf 116061638510497148659564608) (.fork (leaf 116061638510497148122693696) (leaf 116061638510494949099438144))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116061638501487749844697152) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304359002305)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 9482770506747171700960))))))
def RootsRRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRL
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)))) (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (.fork (leaf 3318163) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3391749) (leaf 3416479))) (.fork (leaf 3424517) (.fork (leaf 3449251) (leaf 3457285))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3490053)) (.fork (leaf 3514795) (.fork (leaf 3522821) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3211529))) (.fork (leaf 3227913) (.fork (leaf 3260681) (leaf 3293449))))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3244301) (leaf 3260685)))) (.fork (.fork (leaf 3293453) (.fork (leaf 3326221) (leaf 3162383))) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3260687))))))
def RootsRRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLL
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293455) (leaf 3326223)) (.fork (leaf 3375377) (.fork (leaf 3408145) (leaf 3440913)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833))) (.fork (leaf 3358995) (.fork (leaf 3391763) (leaf 3424531))))) (.fork (.fork (.fork (leaf 3473683) (leaf 3490067)) (.fork (leaf 3522835) (.fork (leaf 3178773) (leaf 3195157)))) (.fork (.fork (leaf 3227925) (.fork (leaf 3277077) (leaf 3293461))) (.fork (leaf 3326229) (.fork (leaf 3162391) (leaf 3211543))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3293463) (.fork (leaf 3326231) (leaf 3375385)))) (.fork (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689))) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3162395))))) (.fork (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3293467) (leaf 3326235)))) (.fork (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925))) (.fork (leaf 3473693) (.fork (leaf 3490077) (leaf 3522845))))))
def RootsRRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRL
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3473695) (leaf 3490079)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3178785) (leaf 3211553))) (.fork (leaf 3244321) (.fork (leaf 3277089) (leaf 3293473))))) (.fork (.fork (.fork (leaf 3326241) (.fork (leaf 3359011) (leaf 3391779))) (.fork (leaf 3424547) (.fork (leaf 3457315) (leaf 3522851)))) (.fork (.fork (leaf 3178789) (.fork (leaf 3195173) (leaf 3227941))) (.fork (leaf 3260709) (.fork (leaf 3309861) (leaf 3326245))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162407) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3260711) (leaf 3309863)))) (.fork (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169))) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473))))) (.fork (.fork (.fork (leaf 3522857) (leaf 3162411)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3260715)))) (.fork (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))))))
def RootsRRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLL
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3440943)))) (.fork (.fork (leaf 3457327) (.fork (leaf 3506479) (leaf 3522863))) (.fork (leaf 3178801) (.fork (leaf 3211569) (leaf 3244337))))) (.fork (.fork (.fork (leaf 3260721) (leaf 3309873)) (.fork (leaf 3326257) (.fork (leaf 3277107) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (leaf 3178809) (.fork (leaf 3211577) (leaf 3227961))) (.fork (leaf 3277113) (.fork (leaf 3309881) (leaf 3326265))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (leaf 3522875) (.fork (leaf 3178813) (leaf 3195197))) (.fork (leaf 3244349) (.fork (leaf 3277117) (leaf 3309885))))))
def RootsRRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRL
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326269) (leaf 3162431)) (.fork (leaf 3211583) (.fork (leaf 3244351) (leaf 3277119)))) (.fork (.fork (leaf 3309887) (.fork (leaf 3326271) (leaf 3350935))) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3260741))) (.fork (leaf 3293509) (.fork (leaf 3342661) (leaf 3162439))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3408201) (.fork (leaf 3424585) (leaf 3457353))) (.fork (leaf 3490121) (.fork (leaf 3539273) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (leaf 3375437) (.fork (leaf 3391821) (leaf 3440973))) (.fork (leaf 3457357) (.fork (leaf 3490125) (leaf 3539277))))))
def RootsRRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLL
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3260753) (leaf 3293521)))) (.fork (.fork (leaf 3342673) (.fork (leaf 3162451) (leaf 3195219))) (.fork (leaf 3227987) (.fork (leaf 3277139) (leaf 3342675))))) (.fork (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3473749) (leaf 3490133)))) (.fork (.fork (leaf 3539285) (.fork (leaf 3359063) (leaf 3408215))) (.fork (leaf 3424599) (.fork (leaf 3473751) (leaf 3490135))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539287) (leaf 3178841)) (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3277145)))) (.fork (.fork (leaf 3293529) (.fork (leaf 3342681) (leaf 3359067))) (.fork (leaf 3391835) (.fork (leaf 3440987) (leaf 3473755))))) (.fork (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3178845) (.fork (leaf 3195229) (leaf 3244381)))) (.fork (.fork (leaf 3277149) (.fork (leaf 3293533) (leaf 3342685))) (.fork (leaf 3162463) (.fork (leaf 3211615) (leaf 3244383))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))))) (.fork (.fork (.fork (leaf 3162467) (.fork (leaf 3195235) (leaf 3228003))) (.fork (leaf 3309923) (.fork (leaf 3342691) (leaf 3375461)))) (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (leaf 3506533) (.fork (leaf 3539301) (leaf 3359079))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408231) (leaf 3424615)) (.fork (leaf 3457383) (.fork (leaf 3539303) (leaf 3178857)))) (.fork (.fork (leaf 3211625) (.fork (leaf 3228009) (leaf 3260777))) (.fork (leaf 3309929) (.fork (leaf 3342697) (leaf 3359083))))) (.fork (.fork (.fork (leaf 3391851) (leaf 3441003)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3178861)))) (.fork (.fork (leaf 3195245) (.fork (leaf 3244397) (leaf 3260781))) (.fork (leaf 3309933) (.fork (leaf 3342701) (leaf 3162479))))))
def RootsRRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLL
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241))) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3359091) (.fork (leaf 3391859) (leaf 3424627)))) (.fork (.fork (leaf 3473779) (.fork (leaf 3539315) (leaf 3195253))) (.fork (leaf 3228021) (.fork (leaf 3277173) (leaf 3342709))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162487) (leaf 3211639)) (.fork (leaf 3228023) (.fork (leaf 3252619) (leaf 3277175)))) (.fork (.fork (leaf 3342711) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3309947)))) (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))))
def RootsRRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRL
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))) (.fork (leaf 3178881) (.fork (leaf 3211649) (leaf 3244417))))) (.fork (.fork (.fork (leaf 3277185) (leaf 3309953)) (.fork (leaf 3342721) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 1105931))) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (.fork (leaf 10470088732) (leaf 10603446279)))) (.fork (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11677319175))))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 12885426183))) (.fork (leaf 12886007872) (.fork (leaf 647175) (leaf 1695751))))))
def RootsRRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLL
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319))))) (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 647179) (.fork (leaf 1695755) (leaf 1138767))) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 9664323600))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (leaf 85772107743256) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))))
def RootsRRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLL
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))) (.fork (.fork (leaf 92369446043676) (.fork (leaf 94568469331996) (leaf 95667980976156))) (.fork (leaf 98966515908636) (.fork (leaf 100066027552796) (leaf 102265050841116))))) (.fork (.fork (.fork (leaf 105563585773596) (leaf 10469629980)) (.fork (leaf 13892812828) (.fork (leaf 116558702215196) (leaf 123155772080156)))) (.fork (.fork (leaf 125354795368476) (.fork (leaf 131951865233436) (leaf 136349911810076))) (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 92369580261406))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (.fork (leaf 100066161770526) (leaf 102265185058846)))) (.fork (.fork (leaf 105563719991326) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 102265856147496) (.fork (leaf 105564391079976) (leaf 11274936360))))))
def RootsRRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRL
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 102266124582956) (.fork (leaf 105564659515436) (leaf 11543371820))) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996)))) (.fork (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 105564793733166) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 100067638165556)) (.fork (leaf 102266661453876) (.fork (leaf 105565196386356) (leaf 12080242740)))) (.fork (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836))))))
def RootsRRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLL
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 102266795671606) (.fork (leaf 105565330604086) (leaf 12214460470)))) (.fork (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 105565599039546) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 138550948364346))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 123158187999296)))) (.fork (.fork (leaf 125357211287616) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375))))) (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 15302516836)))) (.fork (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391))) (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)), (m.upC 3 0 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [7, 11, 19] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [7, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 36] (by decide)), (m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 0 [0, 20, 36] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), ⟨(m.upC 5 0 [7, 1, 37] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 37] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 1 [1, 21, 37] (by decide)), ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.sepC 7 (by decide)), ⟨(m.upC 7 0 [6, 5, 3] (by decide)), (m.upC 7 0 [6, 5, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [6, 5, 23] (by decide)), ⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 3, 15] (by decide))⟩⟩, ⟨(m.upC 7 0 [6, 3, 23] (by decide)), ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.upC 7 0 [5, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [5, 3, 23] (by decide)), ⟨(m.upC 7 0 [5, 3, 39] (by decide)), (m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)), ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨(m.upC 7 0 [3, 15, 39] (by decide)), ⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 15] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), ⟨(m.upC 7 1 [6, 15, 23] (by decide)), (m.upC 7 1 [6, 15, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [5, 15, 23] (by decide)), (m.upC 7 1 [5, 15, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 23] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.upC 7 1 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [9, 0, 24] (by decide)), (m.upC 8 0 [9, 0, 40] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 0, 24] (by decide)), (m.upC 8 0 [10, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩, ⟨(m.upC 8 1 [9, 10, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 0, 24] (by decide)), ⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), ⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 25, 41] (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), ⟨(m.upC 9 1 [8, 11, 25] (by decide)), (m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 8, 14] (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)), ⟨(m.upC 10 0 [8, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 14] (by decide)), ⟨(m.upC 10 1 [11, 8, 26] (by decide)), (m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [8, 14, 26] (by decide)), ⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 27, 43] (by decide)), ⟨(m.upC 11 0 [3, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 15, 3] (by decide)), (m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)), ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)), ⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 8, 44] (by decide)), ⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [14, 8, 44] (by decide)), ⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 0 [8, 28, 44] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 14, 28] (by decide)), ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 28] (by decide)), ⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 9] (by decide))⟩, ⟨(m.upC 13 0 [12, 15, 5] (by decide)), ⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 5, 29] (by decide)), ⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)), (m.upC 13 0 [15, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 45] (by decide)), ⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)), ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 0 [5, 29, 45] (by decide)), ⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)), ⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 15, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.upC 13 1 [15, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)), ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [15, 29, 45] (by decide)), ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), ⟨(m.upC 14 0 [15, 10, 30] (by decide)), (m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)), ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 30] (by decide)), ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 10] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 6] (by decide)), ⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)), ⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [15, 6, 30] (by decide)), ⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.upC 14 1 [10, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [10, 30, 46] (by decide)), ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 13, 31] (by decide)), ⟨(m.upC 15 0 [14, 13, 47] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 31] (by decide)), ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩, ⟨(m.upC 15 0 [13, 7, 31] (by decide)), ⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), ⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), ⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩, ⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), ⟨(m.upC 15 1 [14, 11, 7] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 47] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), ⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 24, 0] (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 20, 0] (by decide))⟩⟩, ⟨(m.upC 16 0 [18, 24, 0] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 18, 0] (by decide)), ⟨(m.upC 16 1 [17, 20, 0] (by decide)), (m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 20, 0] (by decide)), (m.upC 16 1 [18, 24, 0] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 24, 0] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [16, 19, 21] (by decide)), ⟨(m.upC 17 0 [16, 19, 25] (by decide)), (m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)), ⟨(m.upC 17 0 [16, 21, 49] (by decide)), (m.upC 17 0 [16, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.upC 17 0 [25, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [16, 19, 21] (by decide))⟩, ⟨(m.upC 17 1 [16, 19, 25] (by decide)), ⟨(m.upC 17 1 [16, 19, 49] (by decide)), (m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)), ⟨(m.upC 17 1 [16, 25, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 25, 1] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 16, 22] (by decide)), ⟨(m.upC 18 0 [19, 16, 26] (by decide)), (m.upC 18 0 [19, 16, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [16, 22, 26] (by decide)), ⟨(m.upC 18 0 [16, 22, 50] (by decide)), (m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 16, 22] (by decide)), (m.upC 18 1 [19, 16, 26] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 16, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [16, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [16, 22, 50] (by decide)), ⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), ⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 27, 51] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [17, 27, 3] (by decide)), ⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [23, 27, 3] (by decide)), ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩⟩, ⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)), ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), ⟨(m.upC 19 1 [18, 23, 3] (by decide)), (m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)), (m.upC 19 1 [18, 27, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 3, 51] (by decide)), ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)), ⟨(m.upC 19 1 [17, 27, 3] (by decide)), (m.upC 19 1 [17, 27, 51] (by decide))⟩⟩, ⟨(m.upC 19 1 [17, 3, 51] (by decide)), ⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.sepC 20 (by decide)), ⟨(m.upC 20 0 [21, 22, 16] (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 16, 28] (by decide))⟩, ⟨(m.upC 20 0 [21, 16, 52] (by decide)), ⟨(m.upC 20 0 [21, 28, 52] (by decide)), (m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 0 [22, 16, 52] (by decide)), ⟨(m.upC 20 0 [22, 28, 52] (by decide)), (m.upC 20 0 [16, 28, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 16] (by decide)), ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)), ⟨(m.upC 20 1 [21, 16, 52] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩⟩, ⟨(m.upC 20 1 [22, 16, 28] (by decide)), ⟨(m.upC 20 1 [22, 16, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 23, 17] (by decide)), (m.upC 21 0 [20, 23, 29] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 5] (by decide)), ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)), ⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩, ⟨(m.upC 21 0 [23, 29, 5] (by decide)), ⟨(m.upC 21 0 [23, 29, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 53] (by decide)), ⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), ⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 30] (by decide)), ⟨(m.upC 22 0 [23, 20, 6] (by decide)), (m.upC 22 0 [23, 20, 54] (by decide))⟩⟩, ⟨(m.upC 22 0 [23, 18, 30] (by decide)), ⟨(m.upC 22 0 [23, 18, 6] (by decide)), (m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 30, 54] (by decide)), (m.upC 22 0 [23, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 30, 6] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 0 [18, 30, 6] (by decide)), ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 22 0 [30, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩⟩, ⟨(m.upC 22 1 [23, 20, 30] (by decide)), ⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 54] (by decide)), ⟨(m.upC 22 1 [23, 30, 6] (by decide)), (m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 19] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 7] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 31, 7] (by decide)), ⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 7] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 55] (by decide)), ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)), ⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [19, 7, 55] (by decide)), ⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 21, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 21, 55] (by decide)), ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)), ⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), ⟨(m.sepC 24 (by decide)), (m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [25, 16, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 8, 56] (by decide)), ⟨(m.upC 24 0 [26, 28, 56] (by decide)), (m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)), ⟨(m.upC 24 0 [28, 16, 56] (by decide)), (m.upC 24 0 [28, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)), ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)), ⟨(m.upC 24 1 [25, 8, 56] (by decide)), (m.upC 24 1 [26, 28, 56] (by decide))⟩⟩, ⟨(m.upC 24 1 [26, 16, 56] (by decide)), ⟨(m.upC 24 1 [26, 8, 56] (by decide)), (m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)), (m.sepC 25 (by decide))⟩⟩, ⟨(m.upC 25 0 [24, 27, 29] (by decide)), ⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [27, 29, 57] (by decide)), ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [27, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 0 [29, 17, 9] (by decide)), ⟨(m.upC 25 0 [29, 17, 57] (by decide)), (m.upC 25 0 [29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 27, 17] (by decide)), ⟨(m.upC 25 1 [24, 27, 9] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 17] (by decide)), ⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)), ⟨(m.upC 25 1 [27, 17, 57] (by decide)), (m.upC 25 1 [27, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨(m.upC 26 0 [27, 24, 30] (by decide)), ⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 24, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 26 0 [27, 30, 18] (by decide)), (m.upC 26 0 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [27, 30, 58] (by decide)), ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [27, 10, 58] (by decide)), ⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [30, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [27, 24, 30] (by decide)), ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), ⟨(m.upC 27 0 [26, 19, 59] (by decide)), (m.upC 27 0 [26, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)), (m.upC 27 0 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 11, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), ⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 24] (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 30, 12] (by decide)), ⟨(m.upC 28 0 [29, 30, 60] (by decide)), (m.upC 28 0 [29, 24, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [29, 20, 60] (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [30, 20, 12] (by decide)), ⟨(m.upC 28 0 [30, 20, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [24, 20, 12] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 24] (by decide)), ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩⟩, ⟨(m.upC 28 1 [29, 30, 60] (by decide)), ⟨(m.upC 28 1 [29, 24, 20] (by decide)), (m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), ⟨(m.upC 28 1 [29, 20, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 24, 20] (by decide)), ⟨(m.upC 28 1 [30, 24, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), ⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)), ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [28, 31, 61] (by decide)), ⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 21, 61] (by decide)), ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide)), ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 31, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 21] (by decide)), ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), ⟨(m.upC 29 1 [28, 21, 61] (by decide)), (m.upC 29 1 [28, 13, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)), ⟨(m.upC 29 1 [21, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩, ⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)), ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 26, 22] (by decide)), ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)), ⟨(m.upC 30 0 [28, 22, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [26, 22, 14] (by decide)), ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)), ⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 28, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)), ⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), ⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 27, 15] (by decide)), ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), ⟨(m.upC 31 0 [29, 27, 23] (by decide)), (m.upC 31 0 [29, 27, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 27, 63] (by decide)), ⟨(m.upC 31 0 [29, 23, 15] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.upC 31 0 [27, 23, 15] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 63] (by decide)), ⟨(m.upC 31 0 [27, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29, 27] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 15] (by decide)), ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), ⟨(m.upC 31 1 [30, 27, 63] (by decide)), (m.upC 31 1 [30, 23, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 23, 15] (by decide)), ⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 23, 15] (by decide)), ⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), ⟨(m.upC 33 0 [35, 41, 1] (by decide)), (m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), ⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 49, 1] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.pinC 34 0 (by decide))⟩, ⟨(m.pinC 34 1 (by decide)), ⟨(m.upC 34 0 [35, 38] (by decide)), (m.upC 34 0 [35, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50] (by decide)), ⟨(m.upC 34 0 [35, 2] (by decide)), (m.upC 34 0 [38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 50] (by decide)), ⟨(m.upC 34 0 [42, 50] (by decide)), (m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38] (by decide)), ⟨(m.upC 34 1 [35, 42] (by decide)), (m.upC 34 1 [35, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 2] (by decide)), ⟨(m.upC 34 1 [38, 42] (by decide)), (m.upC 34 1 [38, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [42, 50] (by decide)), ⟨(m.upC 34 1 [42, 2] (by decide)), (m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), ⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), ⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩, ⟨(m.upC 35 1 [34, 39, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 51] (by decide)), (m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.pinC 36 0 (by decide)), ⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 0 [37, 44] (by decide)), ⟨(m.upC 36 0 [37, 52] (by decide)), (m.upC 36 0 [37, 4] (by decide))⟩⟩, ⟨(m.upC 36 0 [38, 44] (by decide)), ⟨(m.upC 36 0 [38, 52] (by decide)), (m.upC 36 0 [44, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 36 0 [44, 4] (by decide)), (m.upC 36 0 [52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)), ⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 1 [37, 52] (by decide)), ⟨(m.upC 36 1 [37, 4] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩⟩, ⟨(m.upC 36 1 [38, 52] (by decide)), ⟨(m.upC 36 1 [44, 52] (by decide)), (m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 33] (by decide)), ⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)), ⟨(m.upC 37 1 [36, 33, 45] (by decide)), (m.upC 37 1 [36, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 1 [36, 33, 5] (by decide)), ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩⟩, ⟨(m.upC 38 1 [36, 34, 46] (by decide)), ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 0 [35, 47, 7] (by decide)), ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [37, 47, 55] (by decide)), ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), ⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 56, 8] (by decide))⟩, ⟨(m.upC 40 0 [42, 44, 56] (by decide)), ⟨(m.upC 40 0 [42, 56, 8] (by decide)), (m.upC 40 0 [44, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), ⟨(m.upC 40 1 [41, 42, 56] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩⟩, ⟨(m.upC 40 1 [41, 56, 8] (by decide)), ⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 43, 45] (by decide)), (m.upC 41 0 [40, 43, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)), ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [43, 45, 33] (by decide)), (m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)), ⟨(m.upC 41 0 [45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 43, 33] (by decide)), ⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 33, 57] (by decide)), ⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨(m.upC 42 0 [43, 40, 34] (by decide)), ⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 10] (by decide)), ⟨(m.upC 42 0 [46, 34, 58] (by decide)), (m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩⟩, ⟨(m.upC 42 1 [43, 46, 34] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 58] (by decide)), ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), ⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [47, 35, 59] (by decide)), ⟨(m.upC 43 0 [47, 35, 11] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 46, 36] (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 40, 36] (by decide)), ⟨(m.upC 44 0 [45, 36, 60] (by decide)), (m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩, ⟨(m.upC 44 0 [46, 36, 12] (by decide)), ⟨(m.upC 44 0 [40, 36, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 36, 60] (by decide)), ⟨(m.upC 44 1 [45, 36, 12] (by decide)), (m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)), (m.upC 44 1 [46, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 36, 12] (by decide)), ⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), ⟨(m.upC 45 0 [44, 41, 61] (by decide)), (m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)), (m.upC 45 0 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 61] (by decide)), ⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)), ⟨(m.upC 45 0 [47, 61, 13] (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 41, 61] (by decide)), (m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [41, 37, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩, ⟨(m.upC 46 0 [47, 44, 62] (by decide)), ⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 62] (by decide)), ⟨(m.upC 46 0 [44, 42, 14] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)), ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)), ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)), ⟨(m.upC 47 0 [46, 45, 63] (by decide)), (m.upC 47 0 [46, 45, 15] (by decide))⟩⟩, ⟨(m.upC 47 0 [46, 43, 39] (by decide)), ⟨(m.upC 47 0 [46, 43, 63] (by decide)), (m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 63, 15] (by decide)), ⟨(m.upC 47 0 [45, 43, 39] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)), ⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 39, 15] (by decide))⟩⟩, ⟨(m.upC 47 0 [45, 63, 15] (by decide)), ⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 15] (by decide)), ⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 43, 15] (by decide)), ⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 52, 56] (by decide)), ⟨(m.upC 48 0 [49, 56, 16] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56, 16] (by decide)), ⟨(m.upC 48 0 [52, 56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50, 56] (by decide)), ⟨(m.upC 48 1 [49, 52, 56] (by decide)), (m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.upC 48 1 [50, 56, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 33] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 57, 17] (by decide)), ⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), ⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.upC 49 1 [51, 53, 57] (by decide)), (m.upC 49 1 [51, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [51, 53, 17] (by decide)), ⟨(m.upC 49 1 [51, 57, 33] (by decide)), (m.upC 49 1 [51, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 57, 17] (by decide)), ⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.upC 49 1 [57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), ⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 34] (by decide)), ⟨(m.upC 50 0 [51, 58, 34] (by decide)), (m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 0 [54, 58, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [54, 34, 18] (by decide)), ⟨(m.upC 50 0 [58, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 58, 34] (by decide)), ⟨(m.upC 50 1 [51, 34, 18] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.upC 50 1 [54, 58, 34] (by decide)), (m.upC 50 1 [54, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [58, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 19] (by decide)), ⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [55, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)), (m.upC 51 1 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)), (m.upC 52 0 [53, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 60, 36] (by decide)), ⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩, ⟨(m.upC 52 0 [60, 36, 20] (by decide)), ⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 60, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 36, 20] (by decide)), ⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)), ⟨(m.upC 52 1 [48, 36, 20] (by decide)), (m.upC 52 1 [60, 36, 20] (by decide))⟩⟩, ⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 61] (by decide)), ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), ⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 49, 61] (by decide)), ⟨(m.upC 53 1 [52, 49, 21] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 61, 37] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [49, 37, 21] (by decide)), ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 22] (by decide)), ⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)), ⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [52, 62, 22] (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), ⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩, ⟨(m.sepC 55 (by decide)), ⟨(m.upC 55 0 [54, 53, 51] (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 63] (by decide)), ⟨(m.upC 55 0 [54, 51, 39] (by decide)), (m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [54, 63, 39] (by decide)), ⟨(m.upC 55 0 [54, 63, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩, ⟨(m.upC 55 0 [53, 51, 63] (by decide)), ⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 63, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 39, 23] (by decide)), ⟨(m.upC 55 0 [51, 63, 39] (by decide)), (m.upC 55 0 [51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 63] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 23] (by decide)), ⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 63, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 56 0 (by decide)), ⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), ⟨(m.upC 56 0 [57, 48] (by decide)), (m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)), (m.upC 56 0 [58, 60] (by decide))⟩, ⟨(m.upC 56 0 [58, 48] (by decide)), ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48] (by decide)), ⟨(m.upC 56 0 [60, 40] (by decide)), (m.upC 56 0 [60, 24] (by decide))⟩⟩, ⟨(m.upC 56 0 [48, 40] (by decide)), ⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), ⟨(m.upC 56 1 [57, 58] (by decide)), (m.upC 56 1 [57, 60] (by decide))⟩⟩, ⟨(m.upC 56 1 [57, 48] (by decide)), ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60] (by decide)), ⟨(m.upC 56 1 [58, 48] (by decide)), (m.upC 56 1 [58, 40] (by decide))⟩⟩, ⟨(m.upC 56 1 [58, 24] (by decide)), ⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩, ⟨(m.upC 56 1 [48, 24] (by decide)), ⟨(m.upC 56 1 [40, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩⟩, ⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 41] (by decide)), ⟨(m.upC 57 0 [56, 49, 25] (by decide)), (m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [56, 59, 61] (by decide)), (m.upC 57 1 [56, 59, 49] (by decide))⟩⟩, ⟨(m.upC 57 1 [56, 59, 41] (by decide)), ⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 49, 41] (by decide)), ⟨(m.upC 57 1 [56, 49, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 56, 50] (by decide)), ⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 26] (by decide)), ⟨(m.upC 58 0 [56, 50, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 56, 62] (by decide)), (m.upC 58 1 [59, 56, 50] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 56, 42] (by decide)), ⟨(m.upC 58 1 [59, 56, 26] (by decide)), (m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 50, 26] (by decide)), ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 63, 51] (by decide)), (m.upC 59 0 [58, 63, 43] (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 63, 27] (by decide)), ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [58, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)), (m.upC 59 0 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [57, 43, 27] (by decide)), ⟨(m.upC 59 0 [63, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), ⟨(m.upC 59 0 [51, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 51] (by decide)), ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 63, 51] (by decide)), ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), ⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩, ⟨(m.upC 60 0 [61, 62, 56] (by decide)), ⟨(m.upC 60 0 [61, 56, 52] (by decide)), (m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)), ⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), ⟨(m.upC 60 0 [56, 52, 28] (by decide)), (m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 62, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), ⟨(m.upC 60 1 [61, 56, 44] (by decide)), (m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)), ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [56, 52, 28] (by decide)), ⟨(m.upC 60 1 [56, 44, 28] (by decide)), (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 63, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 53, 29] (by decide)), ⟨(m.upC 61 0 [60, 45, 29] (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [63, 57, 45] (by decide)), ⟨(m.upC 61 0 [63, 53, 45] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)), ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [63, 53, 29] (by decide)), ⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [57, 53, 29] (by decide)), (m.upC 61 1 [57, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [53, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [63, 60, 46] (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [63, 58, 46] (by decide)), ⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 46, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.upC 62 0 [60, 54, 30] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 46, 30] (by decide)), ⟨(m.upC 62 0 [58, 54, 46] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [58, 46, 30] (by decide)), ⟨(m.upC 62 0 [54, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), ⟨(m.upC 62 1 [63, 60, 30] (by decide)), (m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 58, 46] (by decide)), (m.upC 62 1 [63, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 46] (by decide)), ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [58, 54, 46] (by decide)), ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), ⟨(m.upC 63 0 [62, 61, 55] (by decide)), (m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 47] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)), ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 47] (by decide)), ⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩⟩, ⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 55] (by decide)), ⟨(m.upC 63 1 [62, 61, 47] (by decide)), (m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)), ⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩⟩, ⟨⟨(m.conC 5 (by decide)), ⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨(m.bitC 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 1 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)), (m.bitC 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 1 5 (by decide)), (m.conC 11 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨(m.bitC 3 2 (by decide)), ⟨(m.bitC 3 3 (by decide)), (m.bitC 3 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 5 (by decide)), (m.bitC 5 0 (by decide))⟩, ⟨(m.bitC 5 1 (by decide)), ⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 4 (by decide)), ⟨(m.bitC 5 5 (by decide)), (m.bitC 6 0 (by decide))⟩⟩, ⟨(m.bitC 6 1 (by decide)), ⟨(m.bitC 6 2 (by decide)), (m.bitC 6 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 6 4 (by decide)), (m.bitC 6 5 (by decide))⟩, ⟨(m.bitC 7 0 (by decide)), ⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 3 (by decide)), ⟨(m.bitC 7 4 (by decide)), (m.bitC 7 5 (by decide))⟩⟩, ⟨(m.bitC 8 0 (by decide)), ⟨(m.bitC 8 1 (by decide)), (m.bitC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 8 3 (by decide)), (m.bitC 8 4 (by decide))⟩, ⟨(m.bitC 8 5 (by decide)), ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 2 (by decide)), ⟨(m.bitC 9 3 (by decide)), (m.bitC 9 4 (by decide))⟩⟩, ⟨(m.bitC 9 5 (by decide)), ⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩, ⟨(m.bitC 10 4 (by decide)), ⟨(m.bitC 10 5 (by decide)), (m.bitC 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩, ⟨(m.bitC 11 4 (by decide)), ⟨(m.bitC 11 5 (by decide)), (m.bitC 12 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 (by decide)), (m.bitC 12 2 (by decide))⟩, ⟨(m.bitC 12 3 (by decide)), ⟨(m.bitC 12 4 (by decide)), (m.bitC 12 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 (by decide)), ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨(m.bitC 13 3 (by decide)), ⟨(m.bitC 13 4 (by decide)), (m.bitC 13 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩, ⟨(m.bitC 14 2 (by decide)), ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), ⟨(m.bitC 15 0 (by decide)), (m.bitC 15 1 (by decide))⟩⟩, ⟨(m.bitC 15 2 (by decide)), ⟨(m.bitC 15 3 (by decide)), (m.bitC 15 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 15 5 (by decide)), ⟨(m.bitC 16 0 (by decide)), (m.bitC 16 1 (by decide))⟩⟩, ⟨(m.bitC 16 2 (by decide)), ⟨(m.bitC 16 3 (by decide)), (m.bitC 16 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 (by decide)), ⟨(m.bitC 17 1 (by decide)), (m.bitC 17 2 (by decide))⟩⟩, ⟨(m.bitC 17 3 (by decide)), ⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩, ⟨(m.bitC 18 2 (by decide)), ⟨(m.bitC 18 3 (by decide)), (m.bitC 18 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 5 (by decide)), ⟨(m.bitC 19 0 (by decide)), (m.bitC 19 1 (by decide))⟩⟩, ⟨(m.bitC 19 2 (by decide)), ⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 5 (by decide)), (m.bitC 20 0 (by decide))⟩, ⟨(m.bitC 20 1 (by decide)), ⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 (by decide)), ⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 22 0 (by decide)), ⟨(m.bitC 22 1 (by decide)), (m.bitC 22 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 3 (by decide)), ⟨(m.bitC 22 4 (by decide)), (m.bitC 22 5 (by decide))⟩⟩, ⟨(m.bitC 23 0 (by decide)), ⟨(m.bitC 23 1 (by decide)), (m.bitC 23 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 23 3 (by decide)), (m.bitC 23 4 (by decide))⟩, ⟨(m.bitC 23 5 (by decide)), ⟨(m.bitC 24 3 (by decide)), (m.bitC 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 (by decide)), ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩, ⟨(m.bitC 25 4 (by decide)), ⟨(m.bitC 25 5 (by decide)), (m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 26 1 (by decide)), (m.bitC 26 2 (by decide))⟩, ⟨(m.bitC 26 3 (by decide)), ⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 27 0 (by decide)), ⟨(m.bitC 27 1 (by decide)), (m.bitC 27 2 (by decide))⟩⟩, ⟨(m.bitC 27 3 (by decide)), ⟨(m.bitC 27 4 (by decide)), (m.bitC 27 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩, ⟨(m.bitC 28 2 (by decide)), ⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 28 5 (by decide)), ⟨(m.bitC 29 0 (by decide)), (m.bitC 29 1 (by decide))⟩⟩, ⟨(m.bitC 29 2 (by decide)), ⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 5 (by decide)), (m.bitC 30 0 (by decide))⟩, ⟨(m.bitC 30 1 (by decide)), ⟨(m.bitC 30 2 (by decide)), (m.bitC 30 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 4 (by decide)), ⟨(m.bitC 30 5 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨(m.bitC 31 0 (by decide)), ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩, ⟨(m.bitC 31 5 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩, ⟨(m.bitC 33 4 (by decide)), ⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩, ⟨(m.bitC 34 3 (by decide)), ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 (by decide)), ⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩⟩, ⟨(m.bitC 35 4 (by decide)), ⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩, ⟨(m.bitC 36 3 (by decide)), ⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 (by decide)), ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 2 (by decide))⟩⟩, ⟨(m.bitC 37 3 (by decide)), ⟨(m.bitC 37 4 (by decide)), (m.bitC 37 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩, ⟨(m.bitC 39 2 (by decide)), ⟨(m.bitC 39 3 (by decide)), (m.bitC 39 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 5 (by decide)), ⟨(m.bitC 40 0 (by decide)), (m.bitC 40 1 (by decide))⟩⟩, ⟨(m.bitC 40 2 (by decide)), ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), ⟨(m.bitC 41 3 (by decide)), (m.bitC 41 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 5 (by decide)), ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨(m.bitC 42 2 (by decide)), ⟨(m.bitC 42 3 (by decide)), (m.bitC 42 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 42 5 (by decide)), (m.bitC 43 0 (by decide))⟩, ⟨(m.bitC 43 1 (by decide)), ⟨(m.bitC 43 2 (by decide)), (m.bitC 43 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 4 (by decide)), ⟨(m.bitC 43 5 (by decide)), (m.bitC 44 0 (by decide))⟩⟩, ⟨(m.bitC 44 1 (by decide)), ⟨(m.bitC 44 2 (by decide)), (m.bitC 44 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.bitC 45 0 (by decide)), ⟨(m.bitC 45 1 (by decide)), (m.bitC 45 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 3 (by decide)), ⟨(m.bitC 45 4 (by decide)), (m.bitC 45 5 (by decide))⟩⟩, ⟨(m.bitC 46 0 (by decide)), ⟨(m.bitC 46 1 (by decide)), (m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 3 (by decide)), (m.bitC 46 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 46 5 (by decide)), (m.bitC 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 (by decide)), ⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩⟩, ⟨(m.bitC 47 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 (by decide)), ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩⟩, ⟨(m.bitC 48 4 (by decide)), ⟨(m.bitC 48 5 (by decide)), (m.bitC 49 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 (by decide)), ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨(m.bitC 49 4 (by decide)), ⟨(m.bitC 49 5 (by decide)), (m.bitC 50 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 50 1 (by decide)), (m.bitC 50 2 (by decide))⟩, ⟨(m.bitC 50 3 (by decide)), ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 (by decide)), ⟨(m.bitC 51 2 (by decide)), (m.bitC 51 3 (by decide))⟩⟩, ⟨(m.bitC 51 4 (by decide)), ⟨(m.bitC 51 5 (by decide)), (m.bitC 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 52 1 (by decide)), (m.bitC 52 2 (by decide))⟩, ⟨(m.bitC 52 3 (by decide)), ⟨(m.bitC 52 5 (by decide)), (m.bitC 53 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 (by decide)), ⟨(m.bitC 53 2 (by decide)), (m.bitC 53 3 (by decide))⟩⟩, ⟨(m.bitC 53 4 (by decide)), ⟨(m.bitC 53 5 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 54 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 5 (by decide)), ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩, ⟨(m.bitC 55 2 (by decide)), ⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩, ⟨(m.bitC 56 0 (by decide)), ⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 56 3 (by decide)), ⟨(m.bitC 56 5 (by decide)), (m.bitC 57 1 (by decide))⟩⟩, ⟨(m.bitC 57 2 (by decide)), ⟨(m.bitC 57 3 (by decide)), (m.bitC 57 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩, ⟨(m.bitC 58 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 5 (by decide)), ⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩⟩, ⟨(m.bitC 59 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 59 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 4 (by decide)), (m.bitC 59 5 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 60 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 (by decide)), ⟨(m.bitC 61 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨(m.bitC 61 2 (by decide)), ⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 62 1 (by decide)), (m.bitC 62 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.bitC 62 5 (by decide))⟩⟩, ⟨(m.bitC 63 0 (by decide)), ⟨(m.bitC 63 1 (by decide)), (m.bitC 63 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 63 3 (by decide)), (m.bitC 63 4 (by decide))⟩, ⟨(m.bitC 63 5 (by decide)), ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 0 4 0 (by decide)), ⟨(m.pairC 2 0 4 1 (by decide)), (m.pairC 2 1 4 0 (by decide))⟩⟩, ⟨(m.pairC 2 1 4 1 (by decide)), ⟨(m.pairC 2 0 7 0 (by decide)), (m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)), (m.pairC 2 1 11 0 (by decide))⟩, ⟨(m.pairC 2 0 13 0 (by decide)), ⟨(m.pairC 2 1 13 0 (by decide)), (m.pairC 2 0 14 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 1 14 0 (by decide)), ⟨(m.pairC 2 0 19 0 (by decide)), (m.pairC 2 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 2 0 21 0 (by decide)), ⟨(m.pairC 2 1 21 0 (by decide)), (m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 2 1 22 0 (by decide)), (m.pairC 2 0 25 0 (by decide))⟩, ⟨(m.pairC 2 1 25 0 (by decide)), ⟨(m.pairC 2 0 26 0 (by decide)), (m.pairC 2 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 0 28 0 (by decide)), ⟨(m.pairC 2 1 28 0 (by decide)), (m.pairC 2 0 31 0 (by decide))⟩⟩, ⟨(m.pairC 2 1 31 0 (by decide)), ⟨(m.pairC 2 0 38 0 (by decide)), (m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)), (m.pairC 2 1 38 1 (by decide))⟩, ⟨(m.pairC 2 0 41 0 (by decide)), ⟨(m.pairC 2 1 41 0 (by decide)), (m.pairC 2 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 1 47 0 (by decide)), ⟨(m.pairC 2 0 49 0 (by decide)), (m.pairC 2 1 49 0 (by decide))⟩⟩, ⟨(m.pairC 2 0 55 0 (by decide)), ⟨(m.pairC 2 1 55 0 (by decide)), (m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 2 1 59 0 (by decide)), (m.pairC 2 0 61 0 (by decide))⟩, ⟨(m.pairC 2 1 61 0 (by decide)), ⟨(m.pairC 2 0 62 0 (by decide)), (m.pairC 2 1 62 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 13 0 (by decide)), (m.pairC 4 1 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)), (m.pairC 4 1 14 0 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 0 31 0 (by decide)), (m.pairC 4 1 31 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 0 38 1 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 38 1 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 49 0 (by decide)), ⟨(m.pairC 4 1 49 0 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 59 0 (by decide)), (m.pairC 4 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 61 0 (by decide)), ⟨(m.pairC 4 1 61 0 (by decide)), (m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 62 0 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 13 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 14 0 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 31 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 49 0 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 59 0 (by decide)), ⟨(m.pairC 7 0 61 0 (by decide)), (m.pairC 7 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 13 0 (by decide)), ⟨(m.pairC 11 0 14 0 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 31 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 38 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩, ⟨(m.pairC 11 0 61 0 (by decide)), ⟨(m.pairC 11 0 62 0 (by decide)), (m.pairC 13 0 14 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 13 0 19 0 (by decide)), ⟨(m.pairC 13 0 21 0 (by decide)), (m.pairC 13 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 13 0 25 0 (by decide)), ⟨(m.pairC 13 0 26 0 (by decide)), (m.pairC 13 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 13 0 31 0 (by decide)), (m.pairC 13 0 38 0 (by decide))⟩, ⟨(m.pairC 13 0 38 1 (by decide)), ⟨(m.pairC 13 0 41 0 (by decide)), (m.pairC 13 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 13 0 49 0 (by decide)), ⟨(m.pairC 13 0 55 0 (by decide)), (m.pairC 13 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 13 0 61 0 (by decide)), ⟨(m.pairC 13 0 62 0 (by decide)), (m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)), (m.pairC 14 0 22 0 (by decide))⟩, ⟨(m.pairC 14 0 25 0 (by decide)), ⟨(m.pairC 14 0 26 0 (by decide)), (m.pairC 14 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 14 0 31 0 (by decide)), ⟨(m.pairC 14 0 38 0 (by decide)), (m.pairC 14 0 38 1 (by decide))⟩⟩, ⟨(m.pairC 14 0 41 0 (by decide)), ⟨(m.pairC 14 0 47 0 (by decide)), (m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 14 0 55 0 (by decide)), (m.pairC 14 0 59 0 (by decide))⟩, ⟨(m.pairC 14 0 61 0 (by decide)), ⟨(m.pairC 14 0 62 0 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 31 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 49 0 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 59 0 (by decide)), ⟨(m.pairC 19 0 61 0 (by decide)), (m.pairC 19 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 31 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 1 (by decide)), ⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 49 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 61 0 (by decide)), ⟨(m.pairC 21 0 62 0 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩, ⟨(m.pairC 22 0 31 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 38 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 41 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 49 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 59 0 (by decide)), (m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 62 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 31 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 1 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 49 0 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)), (m.pairC 25 0 62 0 (by decide))⟩, ⟨(m.pairC 26 0 28 0 (by decide)), ⟨(m.pairC 26 0 31 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 38 1 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 49 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 61 0 (by decide)), (m.pairC 26 0 62 0 (by decide))⟩, ⟨(m.pairC 28 0 31 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 38 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 0 49 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)), (m.pairC 31 0 38 0 (by decide))⟩, ⟨(m.pairC 31 0 38 1 (by decide)), ⟨(m.pairC 31 0 41 0 (by decide)), (m.pairC 31 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 31 0 49 0 (by decide)), ⟨(m.pairC 31 0 55 0 (by decide)), (m.pairC 31 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 31 0 61 0 (by decide)), ⟨(m.pairC 31 0 62 0 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 1 41 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 1 47 0 (by decide)), ⟨(m.pairC 38 0 49 0 (by decide)), (m.pairC 38 1 49 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 1 55 0 (by decide)), (m.pairC 38 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 38 1 59 0 (by decide)), ⟨(m.pairC 38 0 61 0 (by decide)), (m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)), (m.pairC 38 1 62 0 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 49 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 59 0 (by decide)), ⟨(m.pairC 41 0 61 0 (by decide)), (m.pairC 41 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 49 0 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 61 0 (by decide)), ⟨(m.pairC 47 0 62 0 (by decide)), (m.pairC 49 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 49 0 59 0 (by decide)), ⟨(m.pairC 49 0 61 0 (by decide)), (m.pairC 49 0 62 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 59 0 (by decide)), ⟨(m.pairC 55 0 61 0 (by decide)), (m.pairC 55 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 59 0 61 0 (by decide)), ⟨(m.pairC 59 0 62 0 (by decide)), (m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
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
def a0 : List Nat := [2952957952,5100638209,9395605506,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81369497767950,151742536912911,310099059052560,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,59379802542107,340889143185436,85771840229405,94567933251614,94568470122527,367281180872736,376077810765857,21208797218,23356477475,27651444772,55572729894,57720213543,62015180840,53959954473,57720410154,62015377451,62015639596,57718050861,62013018158,195732667797552,230919187501105,230921334984754,195732665831475,230917037920308,459649822396469,477244156055607,512428528144440,512430675628089,477242006474810,512426378563643,28725579836,24427991101,398961164933269543421546559,55572860992,58794086465,63089053762,55033827395,58794152004,63089512517,63086891078,34536232497912903700552,178141553659977,169343313154122,239718501879883,204529832726604,239714204815437,459650896138318,486040249208911,521224621297744,459650894303313,486039175204946,450852653797459,521227842523220,486039173369941,521223545458774,21745864792,25503961178,29798928476,21206896734,56109797472,59867893858,64162861156,55570829414,208931102888039,195736424386664,208930563919977,261707122053226,477245766996075,490440443531372,477245765029997,490439906529390,472846644777071,543216462696560,208932176760945,204533591281778,270505364787315,208931637792884,490441517404277,486042931925110,552013629591671,244119770468472,230925091967097,244119231500410,525629111111803,512434432610428,525628572143741,244120844341374,239722258862207,244120305373312,525630184984705,521231599505538,525629647851651,525629646016644,552017925083269,31947657350,33021399175,31410196616,31409672329,31408623754,33021464715,31947067532,31946543245,31945494670,33020809359,33020285072,33019236497,26576785554,22281818259,66311590036,67385331861,65774129302,65773605015,65772556440,67385397401,66311000218,66310475931,66309427356,67384742045,67384217758,67383169183,60941766816,60940718241,56645750946,302267762492004626020765859,274910391472292,266113224183973,266113223659686,266113222611111,274909317206184,274909316681897,274909315633322,257312834621611,257308539654316,556419732115629,547622564827310,547622564303023,556418657849520,556418657325233,538822176313522,279308438048947,266113761120436,266113760596149,266113759547574,279307900653751,279307900129464,279307899080889,261711418069178,261707123101883,560817778692284,547623101763773,547623101239486,560817241297087,560817240772800,279309511921857,274910928015554,274910927491267,274910926442692,279308974526661,279308974002374,279308972953799,270508584964296,270504289997001,560818852565194,556420268658891,556420268134604,556420267086029,560818315169998,560818314645711,560818313597136,552017925607633,552013630640338,30507002302834934255472677865918677,379611858025047785011482839,25962752060549764298613802255945945,25962752060549764190503218990452955,3723878398533908715133967536349,35421856170492501987551,290175846307156131593326817,33946116849130403926244,35421892403824187412711,374784418815867902207693034,295012731564574974149791980,196734912055399041382967610202922291438,2525699939344351588941450088688,25962752021863695295038104890937585,25962752021863695295038106232688882,25962752079892577412441269565657331,27451673835331179581686,3367337155829698736959615799555,1851340786573205404646491160354512563736836,33588581533914097254983533853282567,311907879299243541086212361,23909610725211147211018,2416152844,4026765582,6174249231,10469216528,36780085522,38390698260,40538181910,44833149208,3490025754,4026896668,7248122142,11543089440,37853958434,38390829348,41612054822,45907022120,120960507810089,129756600832298,116561923903787,116561923379500,129757137703213,120959970414894,129756063437103,411265404080432,411265403556145,391706724319651455163306290,31289353326164871090483,33650536567599693697332,394124871286943072905269557,33945864629959086248246,191337842970935,472847183614264,481643276636473,481643813507386,481642737668411,222127925072188,508035851194685,516831944216894,503637265715519,516832481087808,516831405248833,2525699939344351588937154498882,25962752079892577304348280902127940,25962752060549764298616001279267141,2357267556681259372349974155590,101210296648,2476167837747515523381427867977,2525699946428766109927489311050,110874169675,86178107724,37635807919851809476942,379619974628471217820340560,305892768649057683332469074,111947714899,86177911125,110337102166,111947911511,110876397913,3179170265135377921183988191578,696975387951878086046353748768247048573275,139587144321126226558567657786004550357399794487645,3733767402735228284338795843934,658865096222756303902982649870322852565344,114094936417,28558900489821163078034899138744674,27599554015103870439780,25475964284228668315065503156441447,461828554846805744978694505,473913975381508598435877226,494455678061052546466845036,362213089491720272475294401758472852007816082185458045,2535607095586705494856107430270,115708039551,295012731600610359648588161,4100197654363700845708936089986,2060145022143449308805405741443,2476152119350389026210031047045,113021456774,82956423559,116243075464,301056917940763964056211850,24989077512599129068293972283920779,696978715322273208257674721511243397075342,696978715322085007521190044639684897575313,291385511383846930658562451,36750364204313750999445,461828554846805749273661847,85080409585223917500413821525277938072,30586784912573650032239340662952345,3268312835528038054057002471835,291386101679666085457367453,20203726420095426365493659035701665,126291426936989628764777006963582243236,3060342529211794655077981491621,85080003412094492778006339007473127848,110339330473,111410909610,84567364011,116242747820,102286266797,113023685038,110874038703,101210362288,2476152119350389037211321176497,308311653576219430940381619,301057360662582140735721909,30550979072081988686264,1709784646780773366659653855012440492937658,102284431803,3773395991840173693419877044668,696981374102783336584288512231770890441149,113021522366,83493360063,110337495488,696979375635865440794415236090395668844994,478750269027835068952154563,484784271504135513069195717,3723878398533872666537954611654,3070237586602510439716137669063,101211738569,3773396000105323967912179667402,37783490022612003590605,2535609512110016986025940718033,2198811231504886504404969624018,102285087188,2535609513438380717716632736213,3080149578105511013968670101974,37783417958417406104024,3783299521305122794240196153817,170161387127468202615645079795671437791,105505984992,20771653705709708188292620749050339,470277161668759962972721636,67797605706495997883648211980384342504,3070244840157428127491185906153,1992894264339822927009259099388007521128941,309522645683402684265075182,24015571433298488652639064568369647,696982703330561207784734676854433046139378,302266581756288517379789299,105505788404,3723877189608053071708579172854,461828407236833154376339959,3763492480381354750471275680248,111948763641,4120019211105230444883934450170,309522645611327497235796476,309522645665370692764242429,20771713134087215127864005257826815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21907386703125183769836381694569343678034340679411193703285028206011527363434154859499823013412116130680284845836186102440446833991360332124234344562332047749704172969143578126638360202554876863941521189437974678123409153881426821612845796514498105863405815814399919028028060024739555675271367209532879625201638135879739996511402062774571787885544362299707923443264488380678512981200532580518228239237100239167817095217206146662547766325285214164858848537711361215886070076055663401760459703959844818243549851229766755614382168992009508648543251761408663853957741942035270315568916501515624841147314100923912879339558277555953144974130405349447081683256433658226696227061595008951645968633641138062174911210333088956413098183218879525229646053818368374509708937008045856338497847686665285729979405082409628547405604652840114646853160181718223477070033364728828163946620769604429757477217262518937581422837509671008290546896051426636686237410275378294818893703366214990125596696106019192906634426316781186616402172726045314087771759354679963190220039270826011218923734339820393647221109017875650960182838609803510433523322806325374722544769919152120927750730326756690895118647520790649932063048011943197302208092840140881511424432283593876239549889701211729560678724612726126528737967844208762178925575001433898425611313185572932946105989760505689210446092502702887613740085935532270705435781195375816834609164991263257096184458196291499117246119186959038598824191039053011484608627006292399658233486917643103830893140214211547699364229419758082518057964043640328711134711234025304657841129687514252613434011440006483214906509970467515509070107174831475046662666075245627194878262893350857012206478215358930153809547310531419011326462950173416492465654503752134103526964832330616091757604273400413319905341044844031493319498084625724530121459706435881863385439537839423075817333221081500470298674431117905037738413697621024066250145611187096538896395586312464865426275198142268866693259698504025522419360126214129735644299577751044184114507262331042957016122659939457773967065329130548138615431648656143751622477700018177686892903505891429964405230592905158980691806842500726041862285828361672450958107167586934766311216177521873279203537333334644602294151526570380503391196370743431167198424069722760901963985635221252115653514043036235766978842747856991521473680459184990202628974139049942817330286868359260976049772547693217849303620718182501775735162930001103639792203783411186917518538961052386163172765518707545607355993326288794703157967480951734929725985946356578497052635685224792807964294309353054276025778540269899908488548538371367925828031109608660646537947458469878802532410085692047939863203018515173337907953006354022828029764171514760176201454099045465136120679231918379165302432175912915937261509671211761861787139663453421952527938096276276516812194329435131993075057442856186752655462637489151545841930115322888495152090469174121405226638012992300986427597360353136435189706267838447139819663905056686123630544195810096708757513617171116691097089839293981573984177386235914975861493236726528607681994240649435617289827296775593152149776475746249847266910589828842237958300422183552135817327547820714408335451673047635473512301706312201882860748494644257345777032443062695254023581703472909427022538576301726326532708824926665909838631238712990731477304934912869523498326540622672723602805366746370993522728198675275402633760366209705520772673174217615498808392100365958935249182134886934749485207405529241631573472444837793136388989229420344175108198443111294578575736597140032286617195920476120513384572787081081417453736632865459860456454360317231644367283960914133635386796391777005054893231370977504607782742364993527555749764233442085855928070646010526032713360510090529015530127095052396692268715144264847770326144095809874955097820658173465381349125554007148642821810213430104426544073678477138123301819267131302542039812243578380466242398595347797774675400678727728487445719532060109781305580675659763702111873808325217492432350180496047026112001137615631302288423052133102420798485435698861683791780050163146499474265392034050508313288998963322120381863668287706626947322040036710666089337794466161025946121536825284445946563788802)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535609513290716715134036709889,3050424501049752422387882791426,37783526058004213338628,83493163526,111950074375,4129922732009881355041239863816,3793203041324257920268678074889,102284038666,3773381483992414502928971338251,3783299521305122734857978089997,284130628156466261864092176,3525797111177821447951515521553,5397352080218443683328783474561547331010957842,83493556755,9817300338970708342938067867996694,114095002135,2674044785940832235261180187161,295012731672674566863458842,3723878399419406515654096589339,10385831768338971542009828030419485,1881880445346907620353327534622,101211345440,46773449806549502104435078530350984275945695023653,2535609513438380752900200043047,3050428136091370625695795515944,2535592586705838537843216519721,309522645665335495506235949,2535609513438380695726400180782,25962752021863695295038104622502447,309522645611292299977790003,114094805556,101209903669,696981374102783336584288512231770889916983,26043228021892487421968038046601790,696981373615767788967665741560503438676545,3763492480381408740881655829059,302266581756288516842918468,37192960000856571286087,3050406367162458202950262493769,309522645611314291016176202,37192671561571062813260,555392668548685884668290331002590109766222,3525793483219698919142050632271,25151356598886822673028004585443920,25151386309447765522154602164425297,23041728504950476403144989771960915,3723878398533908730519345599060,30830530399284500837764638853993045,3109780340941191454815375233622,5397395638355251557166957296275062692178432612,25151356598886822673028006196384357,2357267558304590876233798455910,2505862680440595587326104212208,3179170265135377921183987667697,25962752079892577412450068074894066,308312391481982579375969011,86177977077,4120019211105230444888229417729,30550546517581829673837,24989077542822864908519858592584558,696981374102783336584288512231768742433648,70456386216624323759461067773664433012,30506011840789780536712606355067765,111946929014,372358007887384040822150008,43204940494870398008804077117526119290,115170382715,94768239484,3179184777706134175467579642749,37783526090996810486654,461828554846790351815906176,3367340786149004507199608329089,3050356800613450062417428124546,3050356800613450082208637424515,24177890131257704209623073411109766,23041411585044945912668983036089223,30830530399284500837729454481380232,101210493833,30506011840789780536677421982454666,4129908215306549972306515071883,479948568225676996370371469,309515561052550556100367249,4288379048182891887777912722322,3733781910583041524623105069971,361473837903443337249166229,70452816175774495827795735522111001494,101210690455,24989077512599129068293976579412888,114741616916614465504853168477511819004349599355817,479958604479581744309408683,400169500385016218778801068,70457359891139638563532955323616924591,110873777072,86177715121,696975387951878086046353748768250269406130,3060266366442401038075685770163,631607277945756658586032111525664624612276,421290750904516021841359619174730854053129699237218701356341040059,33060294644285462057916,766340220224960597086489285286554528816134349476860894,115168023519,4248716608564269051576838656992,421290750904516021841359619180052309325738395348385715931499631589,1127100279975727031215082469417508452439024,345608983114536385910885032794748534882982320936613178369314623773854081881087]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 102803332667068540985801945345768483400870382607252362892620502280728074856564486683596098034132667007373128100018365924232738963517752112864498624747135424685630522556220895126545032245563134989435502523066570682570138986910264710624785586738911889872415813773251123742482755952121897398026524420441514131842340032978388186568388386874056966621322939206375587187866470028274023428575496641548868744735961926335813654821030907129614588852508932057594720429931261047607423844060822433929424923401423228101300778302304270748701124709601732003928738807728477364633907445445250136094268460190101531054840884140390739497615641041689846171657631350863157643549486971409040681889568665237145310053709682134672194975071378490349724532071833936756844342240595660279224396181257126430447759070196242366449108320393267893763872248351813253438724472799832513856992653055146090499199789966531749361484749096686289319609731857928109194811839567765800789640916111765611082640497909582773245731942774323343519541652451040702453152331042461875016082749439515287872668284847862981247116806887838152432868458532569141010372265654296999290123964039994237388719876480896489033330075289584036320141733105145561974265375417839498532398508225667547831269840113061704985899885890350133894168790406982176173005649553669532543461884561586097226170757903674878316641950532102708672112079907364404825582647729168807608145372284958336396504058675408265138009286487841913013709502918609822318440774116060241040659626968661611556968340407995353351859681130834365670217647168596896756564335817201620511431194195009777751706945409004933227291887097606281520113755690382420304212346285208061898288665315148839447033333488317820857395532587041059993703503179265013392500410508348434669905086698793977098815169682242286852079484154692657320036881601784038329416158084948879864370024179802366462771894230880452813070716396733054371966458373450105355232032899343381897247117521782862168318381456258239114195367958253298357797896166193260984453811003760599391921469372886359750959028004682813386143665487066870758122575482722584224391807231976877479622138806049037932401055443311923876031151428843571533398842035341251478145506960983020328379217479883566584990747471854639018503851858081249441821248910423699790834916809733548473269070108217672231365604922532980561226131228299577868145982250133130188184436130730224770643041136543031736799097628852654017423569109753583494803415048958267390327675285584453554297437703864275893730839445395981619608355126360284051836514369943074137592770149003073171161251989251500690246253147369805496597471491777956843505245076545250732114520993450034087416906890226677663926954137166343016681412824710053396986423274538889702754984820843996929832552248904263179535709816840383666312587692257931816381216249045690078228099416687990712076002308410149989650733504307288157359299176384673014166405011694676480769702411757254214605655109842342613568195872520367582607800793980984660543432285147975727963275718388116130726368376291885969558205454771475236774274552269346321335796254325258481373503694929017369884639549340973579208826123190289208)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [571733533401487125740041675792066562626574,51427093616273928447431594137540387457657433988918298505286696,4612246824929924139,3733781910583005487027845076023,24989077512599129104329370668143672,116242682939,696981374102832873534428389390237650555965,5397411943328352264340736648421506170493899840,3773381483992360453135567295553,24015403004544226530929624579445827,3119763659362643182769737045063,25475914766627096899847914417198152,20771693327045848601883083359392848,1938453072505124126963317885607733932201041,696982703574227489305465605738508566008915,30830530399284500837764636974945365,84415795537755828520043395091476386907,30506011848043778176258150432543836,22717170333583424789525594194351197,25151356598886822673028008880936034,114097165411,115168154724,3119720129029576518541408605286,253228318989209752806616308309103350893,696978715322273227601225813210044405650542,691534197451419366315262964140858274223216,2535607095586705468456820970609,27585315141253940271372237661836403,1393964742372168101180394822171437873501302,3723878398533908723922275439736,3723878398533908688737902826619,25151356598886822673028008880936060,25151356598887265412911171535934589,268405146651490075718423678,30830530399284500837764638585558143,3109858921414614335080339772544,22717170333583424735482398665905281,3763492480676610742045980365954,3080101211478870072072065389699,3060299007143878265344639767685,84566512775,30992789678531565497999752004867211,3773352469772257303688145933453,115169989774,4248750463800889492696113747087,3080135061402197639036995769488,84567299217,25475914766627096899847910121706642,30506011840789780536677421982454931,34156776173469107190387181735416980,77103986340849304360926141043612718231,3050406367162404153154442237081,305893211118361985212912797,1742383309149202565949890904577083706742026,421299790298822888667353906018692992225288320681193187521449596173,25962752060549764298616001279071502,253892933046530587658666959617190630671,102821303568,696979375635865440794415236090395400508690,3783299521305122770042350048531,2080014525801965732134944946546010033034516,3763492480381408725488492254485,2466271570988042082564615312662,30507002302834934255441878655407383,25962752021863695313052498299491608,213351479155282403686396023352931915040,3109780340941191465814249510177,22717170333585490824875045145941282,22717170344465971189690463112795427,3763492480381300654490599134500,3763492480381300654491941311781,111947453734,162184964378319173067663356096038966567,113021064488,374776154674522877107836202,3070166259093691429063660082475,2386998669363005811079865734449,3109852885197285618142229108018,127895220370994013727906730510039206600894300591413,212693274587000040602812841381816407351,4209121870120538982411681273144,3050424501787622185336264856889,33650104151658132510015,5709622410003500588451995308212032030196536654,3723878398533818651929728488785,114094019942,113020540269,110873253230,86177191279,84415795062394107874962914422358676849,3793203032468739777818263033303,213357888426427710587240880756477302245,28272343706907636624837990113225836837244283740350383926024311737624204789,1897351104589892202523482807270799929081427211410051933633105302178786085675374078,2535592586705838500459553658367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 951749895819840403156679342019194991897086845291208301574808616643313130046786760862437992818329810387946169511455584157163240163763812973009628167034386096958922667800594324422580776007924215899132591764057262497620299200430761113286775178928124839432631056199920037855767971234747170400452445989970820816845668416302148356075160300196084775293830886435252188992498532848055961081738444381968690752143232596915880781552722623249497831274929209584300437045451551150308894998076939615136385960192252337602538381556239210378509018719207793658483891408905320005186545169147149450644292067020852910724695284139678954915248543761588091377218345526591971951935868660661718347251772320832208127952074013726066622857666663661535350368706149612763158457906926517845616270479611445170806425580315617115955968041182553144859731211361157709631617468012261481117889361483191355786464076788007100577829074217350302444840917518031352818112106661581734023672083098074361442028945676843932139761811435998071430338445200487287039438527157108893473133025170022287947094640667248428731060917805862846681341190787481657979567298674886546629159199462430894432520402669276876814961231330094719685702640388829804559715354494422962513440329052309484300749368998750160728714855659613184996712517850212546857033208993861343834681028918935482582125154154365249463850584960543270081357051798570073704929298310257552897079848043558545430643562057370664885174432407472556326136770697971140232715378830076721322956898237321634704687391468470923327011723249040879335554423148903272492843467140490009683905615188526238713096121174849448071625638293776656963923451443523266908550961184080372396096300652594942209189510716326755538383266169256862064311989106941797095850396761380799755728939315316546530323683110328228811182195954366107515736545118792554858475041943146481344314840239021623758767008791377549279062374351729422271246348280984868193937791321290995449287317476534045510293736585938432143359438244763808952247545416702035318836362202681194096022893704072891433609990709121375834036162756092572541706144606900284276975434251146625501498904538204370499862954501833703356780705172799884381813310281385877426199290459225623567613513949233624611353632475580130153479482991447863190756323560998356227606875707611578081345075099038303686658704825834878201446571636913494914937540479214172050607703618033259698649275226503471094175863920344357318094701021102122593927416193599052665326943251812140910406043836356432313816193246379272610712846531595221311715541589999341216323007935854944755557542777444942992700105958717665140210584167457557158059310860133627506541316970683871735593557060341535421936537555357104938759228444105115964946700650086105019394398553122333226326847924928149040109455269972454948125478858012085244034054449608947927635174574322463792998829498155406306615005142692131743704028227611328017214703056241767598523796690150939916277937303191132370665398754857771771446417193758812632810563543746220164299617190206883033694562194826735890036181685625302389751052148821938452627955441129579339606603855565141032763156532249033176250848945398416594418914158904144828124)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2080014525801965717620751525415156205393667,461828554846790343225612036,249922448552422044946299815446302037768,4169536812676645655884194387722,3070233959825105641224507954955,2535603468070710108955749685008,24015571418791378817272311907096345,3723878399419406482655862363983,25151356598887265412911167240443738,3179184781248341435964895008603,372366714822651027402135388,421290750904495069754511286014733403639527769021018739431120476017,3733781910583041515824864040818,388074338762350189234427764,5397335743342004957008384139956039195459458936,28272518971245550185427879846635900752270746289515198861015634810969692030,3080149569840360739476367480764,421290750904495069754734293466718709870943126203745223046180280273,25962752021863695313052503131985874,35340392509399096215277373855879135724414936610597029158924543077253027797,2535607095586795566837647448022,2223439724151274592085895711018618315916100962731242991779474158006688078128650208,28272923426395725647984072511093126454638276796698666247656768821890291687,388084079850297972158830568,3070273863969513885511768938473,28272923370445557445024799851862195157695109376650706141615413548540663807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 160075501779220976879862694683005891696956755982406199239367248839116308275504302238365962216190280891433677427904444680860052020013927715386385161194979742023824586705357673290316467553819380064956327910909282739854319512744327123127833697072881542602311432897024853569918300639416162170226983755676348659277439151106400329813063204421933325082000039774723812356321049673331384251350132111288984201443208896410501322465825310540044289393793214771992684383212779233304231403381595016427791515727273826482521908826677637702478964207344456886804296102648536081062162645075849322022325782450728725332566374649330868222193222494093618663113046533469106537105963474949850483412862137003148109546978641593932922543381195168824530376348081421671035372262557576454797918890099512869596970860925194711539468897386662081442020558442395236651683938818309895534901054609331147987389717892241451973158515915508897978864220964319590369170422686276207076516802671325717715921179150098266387240785849778037274942242055886458290318025112550554183216305630789943073323263074347582371851324544582703909170985873880080651321081409048102008918256456245577284457007626577888247800667650007114276917732722026779989559501002034461372462543136595889647992627695584950133303165459875569484819091348111142075541031828259387716057531246320027292340922957055238911367284153008243308802019358626250129096948254085335708061893898047482011712420841535217280028020424282207604027425992927519405076066314058957759714456090615015363811792603670091023120435025791400273877934371350843534054870963833965376285074172956204511988221945530668673262007982373619274938206458757749557836202850271590608874788089661485802785770432375456946736364500576045466346308665516208361296374071055945936166921973397946893503264829363443977580309780948321425185670270719127604956273801700552157277321973770026338910975239806111699930556278020898644550173746252412714273409723201066124508640490625448798307394438709683380437102401814354180448552943659337311954655113908894581764896634038654517062678022945318682042291537982294057006393913684158715045143158203591121339957153695317130626553683015442821742417319817915126051627796081455656580597624859976162599027573297007730781760948621033699582103349163411271133845200006979354181545535249831638750770003882359939541860392694687442970670186222587210841870068372639901258948609325991701625736318824746820807408643959653171161078755749963061809375301290811158637257159232371958605957129928170773896680675007923831907985260261462565815449892837244917558096788370711073879462575629453848246617586479407729974349888775193638617361008517270007561132529725963793922489323036637475777160133988796401469125890512437211463819080886638788507314090104830813561860561861250679006244197572762033356454969417533724471808103875854194377619283737063791455062760594960653288451520167694834836)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [571731539559820266956078559138598772414464,305895129976429694563031043,305893801864919384413313087,231612119898521658402580147937668247865300840225219803923348874550400336697410,275666374351640870198614083,20528056793568072061026324066244676,34831632655246777522246,127329563149991323425126389474728148397843532334453519604893943610294614403845827437959242,3050424501049698372594478258252,111949289549,3723874771756071478709736740944,3733767407458171298338078070869,696981374102783355927101626065837685217379,83086648750900355681845256572353124453,374784271350003903954098279,189424401348636873194902144500269455472,301057360662648111433390193,84415795448678549124518348053125011570,9612955464063916838501131592525276676139279777032563300473,3723878399124258614864468777084,3783299521305122770042350180477,70456386216624325530816945786311743617,9317956058027188911068416241286539404453251273538647955589,99063208070,2047375332365407684828060050160025454385288,454574999821002989960435851,379620269776376397172643980,1747775316915505365225059051482657567086739,84415795418924466409405199440967669909,304674690433802035743037590,114096773271,23204007592448571530990749382809752,23909826915584906827930,127895220419994674564521869248765150071068923041947,33649779844097590302877,35420667275173707651231,26043812332008439020808281221011616,5709671415984737790900041143976249049563830436,23909718829193849739430,383168100815253521239532163320635263188547134939371687,34684040540910610684073,33059484033738884520107,32321614270791040506029,3783299521305050712448312383662,37191986873674107361457,24339961183164980600127593654917299,3724005336778040008708384889012,25962752079892577412450068075026613,303476393019612087007189174,37191554706249824999608,37486702611429177891002,470287197922664710911760572,459410703171527897864083646,3723878398533872701722326571199,25962752021863695313052498836494528,25962752021863695295038104085502145,696982703330719667736835830295285886097602,680637185043761743939122031412482794526915,30506011840789780536690616122513604,33060384698677232179398,3723878398533872701722326702279,85080734133505069652937873131429992651,25962752094399687247816819125557453,374785156793719442012575951,468280382616925646485327670351186534471889,231612230178178564069467519937340870079077170896697695798965198861215783098579,231610683998254216437180581651535373424484760111307838490598045152769727174868,231612230393884468693465866109332734989925671556140309140530628301012104812757,231610684402702787607177480724019584936224322507730542973942271895585973770454,28272909956294013345802684813266051696551668401807544310173264039553964247,28272990836134014797722068814311312755443689313240811931890707350384711896,28272653782499025023124836085508741985667702184505246608826558064752498905,231610794749756265518083465747920207329118516632377324518401357107570406234331,231611678173288654710248257396670578788376430374325762327880417910671052544220,231612230191666765729837936357050347705968908928164835800737326654722086443229,231608917151189438052850998354034630505968932627410962871639923546568434555102,15543196624008529760315719029623310357959369082786945685435833275876906651950810831071,15543196618580775334642442550626345502628509606457450930502353851710486424780872259808,231612119938956637671176572550074395167183389513949356504747465968019521149157,1897362868810328474442043856720853265025706537626757696093157810301861691422316774,231610794749731578530398820668196246823608730924908168979114595432636993149161,231611678132828988453967187699790412084911034615164927548406582007806349449451,30108185147923100735725,32174472685761461819630,27451601799733551110383,34535655966782998518000,34535439789602838223090,27451890065298370402547,34535655962384952006900,29517817271173190392053,31584104809011551475958,29517529023204852635895,30107896891158669957368,26861305980577678694649,33945288085635041663226,360275537912893099765471483,340930363831959589640280316,442483380261475680100227325,336094069753274360757033214,319167042135229309839874303,442485446314837330271344896,423142632894712303955417345,423138205676134613663029506,308303831273901293110204675,272040779628476411782600964,324003336069786156507732229,372364058473490014717516038,3723878398533656423386828151047,1238086331854510674207962863880,3070237586602564485112031549705,1267801729533547841065361479946,30506011840789780194313689543514379,3763492480381408787059264887052,30506011840789485046408510727559437,3783298311641415378067089463566,30911660032861337989466484223645967,35049271596843900279592537636477200,493256788495342665231178001,493257378863210619048630546,4090272371908672979719595071764,105504938261,105507100950,475112864947218479671548184,475123491568991181428037914,106577565979,484794307758040261008234781,484794898125908214825687327,108727867680,489630601404366731524512034,109799250211,109798988068,28272707708975181022711379083296580081721286227136785352118151389182335269,28272707708975181022711379083296563744844604032628249427877477013607323942,28272707708975181022711379083296563735540008062133838317550827591644911911,28272707708975181022711379083608795959018585686133700821928947358557444392,28272707708975181022711379083296563727560096797955310460576198894851299625,28272707708975181022711379083296563740856920045273501809166055832766290218,28272707708975181022711379083296563742186148041058417682069862893046634795,28272707708975181022711379083965607882195075656398272314291321142653131052,28272707708975181022711379083296563727560096797955310460576198894851168557,28272707708975181022711379083296563736869236057918754190454634651925256494,28272707708975181022711379083296563727561232642610929599496762091746793775,231610021551924682938051617451096379449616625293052671092346582986732885416240,231610021551924682938051617456942385998940236965867410423211715076354684655921,231610021686747455748259584978394545496249377456376508471565845737649505999154,231610021551937849385162458768806540246055878687086675309962274720327280793907,231612230326458268730123483484271519405456378605870905259307790317931761408308,231610021551924682938051617450365450181433442623085573066930310538746271373621,231610021551924682938149703160060761849249878515203634683932236646396237617462,231610021632827562413958305389060515322210115784583665968057973992286264924471,231610684335276587643835098098958369351751705757304931071577039132753883207992,231612009470575171432082285572083926540640570942388010891065121310096319486265,231610021551924682938051617456211635180274785506765568006853573562128671873338,28272707708975181022711379083296563727560096797955310460576198894851725627,30255578934535570725180,34682797512225863113021,4863988760683452736,4863953572553267523,3451189146832542180193961953189924458235867503926958366914319051823430,309522645737428285192542536,39845561740338169026890,1897363773104822712631352851317876848088240404185275329371657407757823889038547278,3723877189607998938343701518672,423138205676125801732086097,10385851577797746913249660234963283,9817716331555491812103613364083030,4169536812676645655879899421015,35420883269812655397209,272040779628483008852367706,231605383093061103944998166052412557389357552841945668769898536671208379685214,28272653782499025023124836085999380170069910795744936922933961193572702562,3723878398533530386369204689251,3070237586602510439716138195300,3070237586602564485112032074085,285340734711818994744170854,231607591786695102475481519753950578067437176063377250461854892612442953521512,388084079742198385351596393,3819512132756707694,2416735833167861145145346496879,2525695107773648276458404780400,231610021363185309208973006754417867422249101577286343410868714253809953446258,26043881732822558899625518589286771,30831778316589461103425851427264886,127328955799135006352177199491300530754830883237814658356285311022176979635417341841906039,256319725251937743998359929,270825064199759061132024187,256314706512447436019898752,183777976401605026627983745,2525699944067294602927847086466,249913038346299138246847887147439757701,3070293205454462146271476521350,15543085440985231427156775671518788524718526811400122631641008947347831716716515072392,573439732517219910607994307273175062507307275063966614894775946334790979563791498053615759600045672798601,664272391165903886098524722651838063974795,696978715322273227600782983254887592302989,2476164203885642158507327035790,25962752021863695295038099790010767,231605383093061103543263654987664988503867029756655018139347788221112124348819,15543241088171680367187039988890053473655657800068439825631455855227133927196464159124,308312391481982578569746837,25714074061436107202803846986957597057714872580374637488314793,32764300128355721910699,3723878398533314149815147076012,3070273862641348312204681222573,2476167837747515523384649095598,3179184781248305380766711912880,264782796933714012697237938,308303831273901288814614963,231611678132842153293894779477622789609352539589786090696433147538109555972533,411048357058066173695498679,696981374102783355927101626065837685742008,308312391481967185406958009,3763492480381300689674970962362,277154422952952319775224271699651991997,373576969906822835255122366,277153449070441320806481346283101100481,91546622404,85080409565402373451361176314947869133,2047364697973484414159784232609026472024527,84415389384487846678470526639713196498,696978715159895057752028337808158508751317,25151386309447765522154606459918806,696978715322273223973710376501422668945880,25151386309447765522161203529685465,28883300214535773545715035251448282,443691420259010822885677531,277153449228916991009379161167478528477,2535592584787088904005767174622,24015571418791378763220315990956512,3763492480381300674281539541475,24989077562165678022353925388540388,5709671416650406949511644987904153799609719269,10385831797359241744817104956594663,4159633292952730481638818847208,231608917339937041112521514872653442014407666415906002221015621589178405263849,80427868072397680304756257846635305453,3060313513663706087305293994478,5174273840196140618334971227265175119138003439,82955901424,61149356139072222536005628373580257778,33649959783549092665844,28272748175226669409154418112634244201531129733107552694475939292950469110,37783490024808610929144,299847992139194520522988025,658863766021086012140690360503365366749695]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4492646787903645201220227131462080929962240027846280639481927063547541138677184994221111848541405486522546311599113554926927749577891489807639378229830394103309976190392001885262954082161381884621770377885570041171272895264119513866886748417403233637283016300409131826623480957218668188076246549402043815826349122482290422957998312525766447182911242891277175282902803878993510377457722897316362088037956843799443253612697789084068373133962636306562731350846654348543258042821382878828782377656680371729574101093173273844188361677703484413017427307816164331851503264482189170061881070119365592857258036321935930089114020271811145914650482712648389759937040070202446842725198039838509073085929142161951400506401781853560493179171963465408140747668804826633283259035429535181950723886262762744814795243757731512470934473796562181825852590087178923741702781893191157297973644846132382391851794474641699984656318785947253919648088038949545574235516170768266923373579865499644321889383383221534878478537750128418083621653153822975144386639761779462987691948045548882662247404391786259669639564256433959603946706238330836051819979308323465553553348757594757044443881749887913116086000603267232334162144914538259444167575472362904147774615067342527553511862253801036851721193105289707059617145077833327053705528633991608994940622391994869620048280986486054524795173080436248239773130569491485563745969149113268468062894255588229411210567107987581149645352424946019006805550518015546090460469147458068224739554628605447771302541162219083339998049875388814853991303248246949154858165255055572215215308762310456267653094657603439193015505132077186460950610520780232697764156214487293261952380002374380128943340884573590398339332636583171056637649423378421345821708095870826176842009031498001344085342185890419154377929639475639859029965531254535063799349485804583257986493431367655105534149504176956860669602538248076297982940275117180315781345275573358676269103062123637582511975250067767230714067995975211814239948664905851024485961475992273672098179247247952253628967391137108826559295211426853527368447769294799619594716094314075181369077297462297908549277232003735552397758769429579417167362245791258690604283624496743239219105465221648884890884433560834854240359066273218297100875039226689620520124443612256882821743072352440840966177656293301154011026095274586928719165657107469927365196844443086371372154426516644828677153170201812516042988158940319556828797154328166987289817036139407080384700493182006742610089721731917012613343012739269548906452877546121351002616110438582184908731287505071772147865727538133178517758085414300079736134592245020267015564592956232976600538505629027234242293974653093099147651216654859685182607483223755778643848580947401804692486036851201006811756989881284053907353478567944549735318864524369775398646186036848647774367324448343594182176149953005669425198136391218235284005271052252859739177628548850143642562132617152894187580253402136638784470633642393448190128001630435484595487522731466242082488111563720736998023733336486082031506434445817991317709256920018430863384637111402917919197119152556130325690617856674695407552381191475102658330648822310932244821449443097787205810609685444616858427533997852538261476726782822458386175113628416692587333206470865390315977695243698511537094852555365111329421094628893664577609842613277887745983863327643865530548913095446817775436539083102202439090714823041171643597557664725335224651921012994205835799292121937752229932564243668866010171128863845438297619536553303864283416382991352706614982984547700589467224591289244068245347045653188544763088445183157495311889552296151655930997757050713272240580179656893162825933636715780267812991106059399137875618962879160979601255398692569365370599337452473258229707720610)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [80426732138609165279380033112810232320,309522350535433726526888449,3060328028448395935792596392451,15543226255022025594418937725143335417627714886208961951436849421323216464576802363908,2535609513880958484494896011784,307100218566825491315857930,3109858921414632362678089488907,37191734672094974876173,26043881727984345999176293940337171,19148892559436573398894741836929556,3050424501049698372588841572886,26043881727981984815934859117730344,4549874753373461475668332866597104210155805228,170159034120305716903096051452288178735,170160494651867588470210661073063254578,127329381009958575632058453057665448223945555539264742609802554095928957924324376327395899,1125473186273193690495435806302118689965776031868656193,9219876341950002712538610774481967670696676635023635520068,286549217719415877519022662,84415795537766710180801705832625773130,309522645611320897482627660,3179184781543543384339776281165,84415795537766710180729641638296558160,658856453806637001160085835856969646348881,287759176754973586400647762,287759176754980183470414419,2069121502376488532258625379062502541662806,231609911272279296003932749430111845190311555835685442324554389667329126341208,4107742508908419673,1897345678823749201550503095573355968418701824360774061998233954843151947858352730,295011108088942715088804443,15543137330317208737224457270403329640379492633987500686088230040229015784061261486685,291381968834106118040459871,37045314008291889781345,295012731672674566862412386,5397357526730481009848130093306693315467614821,309520579431865023672654439,2535592584787124932802786138728,295010370201160965587343981,75529227005228871135702049142757231277619619600500240580483695,631633201055779883844005971854961755232883,275662537807290264305572468,307094757591989314265684619,604413935096909969432821738572785043839637,947429195426357972899016057920064030120600,15542966853599718443315642060589256905898826473071427489932613451861202120336246479513,1897311298850523241080364647434936931307145807697701228495922088521359040785062556,9220451096103564276535734445806229433576042059053197990559,28272653759460354037378410886626578795113799497193337715897239041079155360,25962752021863695313052503131855524,277154422952952319775224271699652516518,35126023839124121131690,297428959638095568348846768,696982703574217583366856150860193460918961,84415795537810231953065727845861923527,25962752021863400093072131648690888,1897368296895849224760003879926207866889234981433951446254533622022953652406098633,5665069925588325581724286560884501049091496651,1043087759971321196503022952534545765637676327903699964481453003189477702815819171601155267286,555397985947615214664174516283795818289879,85080409585228759254296400410623384284,696978714185953157066639443543868482525917,696979375635865440794415236090394057906911,1372184672503469469728330842999769879419616,309522645467170511610944225,309522645467163914541177570,25962752060549764262578405214034660,696978715322273238481558189741706977778413,35569087794527936715503,5709671412658179197272943989601627464210356977,13955308070362652726132898336479986,5397134272916944778554550091983957481145277171,309522645683378491520424692,117291216045414290306774278585930667085017601219337,3109856503562993133419739552522,1747775317240073385709877549690813926021926,3109856503562993133419740076839,10225193418219527299371861103900852836386578946086748232507,193451598171349688572156732,3783299521305176813237878627133,28042438110221288938303,3549179592655149889,127330230994299691911854974902897133680433621043724805029754112375022288378109706244102981,1361287663909043520254777381361671472126791,3060342529211758617482721499977,2060180081140026242034640886602,44215464922390280054317526062592732029810838281057,14317775396168736609713657053946614628764294001,1372175367907459352772892260992396011903858,85080409535655540454260971345955560308,696978715159984189434856885181354175929210,227305653569584767202827132,25962752021863400093072132722432893,127329927407817498662617605471946505205373755640116737656383757558839258676570472265456513,231610352984052072618244430080117152433993004314743929320838727399995907939202,290167581445112009000786819,383168099967770758516661133784496903911929639797463940,168822178809387606603971444087015480198,309522645467177111901936519,2535609511666448367960056044424,80423324376848042745348640981354584970,373576969978889226459945867,696981373615926269470915442552304879704974,127329077423474575340578738210035194304259293442921251226438069870940347760357542550477711,45676966728519847455252540986664868638207768664977,33208084954392925543315,67797605706495997293460516603259198357,696981374102832879578614765605614494849942,46408252830414247308187515233161223552744416287659,127329381009958575963544529961770695740944931622954734086527338698012178316536240860470193,309518217960358055976410034,85080734113695610434880810926968806325,85080734133492979066594167933251492795,2416720116099134423836301368252,85080734113695610434880810926969330623,461828554846816746537982913,123626479682905264308842688850356739011,3060338901991577922423774583748,3050424501049752422387882269637,10142403264401336522611082166311878,28883300220580402643788181124979655,309522350427382521721101256,231612230191666766332439702954171701034204693556100811746563449323269399681993,15543196623104787607991458201466879916997697266913820785494136468750422478305096539085,170161711675732422870376417535500098511,31287101203049666485200,231607591786703330400444064408713191871172034197063847345746918497687291468754,3723878398533602380191299312595,3892234614885201898028365323221,5149856654543550161683992724341387257647420915510355088554293553470432,206039913258080851337445453150632975329,3050424501049698372593137064931,24988522910625383073479552463051748,2525667303217666907345894906854,309522645611314290210872295,696975390548056228293004827296912768932843,309522350517465500525960173,4050661917871631396599383661551,3050424501049698372587767831536,18243686561002328203015378067816971579464817652,18243686561005654557808087485114705637470837749,388084079850297963568536566,3773395991840137655824617053175,24989077562165678022353925388409848,3763488853161210035830299433978,1043086268183722349878818192903433661992209529231008660218090374343088579679642042580979325949,231611678281135023397080101399507259013185182470894270961505242154538887977983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10254069502653903588146585361284051649390003579439732320396125081201402438826959450550131105528072082966227610677927674402318897189184758335407873261368136024474171374190431545962756907072028713453640006431776238503819730584573397329358061347488162438351153317628022599142203505599072392535064772811736527532866098719015556450494092977907538558382392095679679839244596327496216651682138771869110275926348245885408618312287691453334705534113496468564906992221640822554486954568089190794083226489672448947703723980073978752102175084809872000876362504998099139666530021534893331862931427684473390778154986464905874356921769537163221050441951688483931432210276284326440395285762072838522332039907776764606472626149359955870151996921035488899104217965505139327677239422451554747109266357726738574401611806097687793736984887851640577855346250711646406845313497610830584525980624306170340219499522421450862746173248148944468953436211722775937649211131525866924000780015665833809171132591523457235697847651688117784789464495365024039925584307507740655248462980085502695755449941752373720171109572571782441656913846090290930206473174433289333683487351849764489962117084851941442235898942942914280654474070987770788068483548198370339826486854448910598618133308010520109452803207476269616516879672640258400249603047595991243410607817811976360470458597838386067900863977039236583360533835003171968052535598036047053958893532394225288159693676249359125900692519773630773251450382539375409831235915987985378417587328604323288430437010559301102568587535573121005761979924125896634218670078231772589828191639632399677040325290016111640147158581809553171292600930701587201414488360788191405073117520439988674721662359122731777561284939575197812794813210609985288769122967711157406174670500149603324929838971669732786748660433976495959061738660244827876314310205692222521304149326153827037002741765153766030987613395588952484005673428215542375404635584256684837416957492398685182885922444487252883340669009739199108161418926376288231278481742212477463597126439202931860658503127036423517388274993539704833140299791786996831858947031834213797287736131644539770013705141888811683163205220869492355358905611871915449008613312282720549717297706568232016394957795751856977326315126469856698826517692839926840362517489010404861075403807063744707131674044795444014479928200780708206562821515515920747009961823605438058932903446122842253812278219636310055376842777582944922695191294034497144131104743166282918371140408282963240307573820234863815763825335508727499761603748266778494844576859607831681640516758449159146488106304254531290596656773750969948875616333135824864142857903063959255641724471225043090030552902492122918138495262442454532766230633080064090567811933546354902348933694633962461104836584695626464214516605388532023738102211550828358553305352338884920510179468328376620648785798277981119640821793533709220494129572797433987868915144970860155119731732816520238249436913443219069935243947295177487040448375679256314459050204922706986897487023553520750187086238245354422523037485332648363323052101101939229176899307851762014900394878915799274515687881456976301980590423415933382171770981584483351498035564845319274940912188278644191468971042474626231966599045929872432901990945955810562677836445867403060436615549294044841795667121479713273849975423869509987139671875289153385248951829287573597717283484)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [455773889440793453876878336,473917517318526729293077505,3783433726238289540885537299460,1043089251941030424954347938163295670110108878270234320574445072520851863337351645466356259846,44215464922390280054317526062592732027611815025671,34241282748907394604041,85080896432399606900892277393736375306,1897366486208689425633936571905379017441937906834047453504102329742450688995007500,374785156793719442013101070,85080409446521439774074362294332333073,2535592586410672580881959853074,3070240004454149668973682400275,67798741600669224645452894423341997077,24989166711981803550128392893144088,3723877189608053051911195859994,24339485793635942417321298967960603,2227012519653604516969650643044061765901342,1897366486208743358691307331754616688711865406554198767654834335956051803004378143,309520579431796873013664801,15543196623104787459715042541253003458413424226670966781499807616508540991961937386530,224882634734066326877936675,295009779797257610433043493,696982698705854903084097495608044758768678,33059303711606328695848,658843159579349969531205120253056537893932,549939509884731427354822205739844720663599,577178715886279451109385750502753301634097,3109856504005751019983640271922,2228539924121150308230227041334,25151386309447765522161199234194487,3723874771756359709085888977992,291381378358321122388450401,2387036148129485328603557600354,3050435381382074904257051630691,3050435381382074908655903448164,696981374102783336583550101968689448754291,309520579431865051323341940,229723357652873638582656167,383168099120271660246173606636245726706099716320599211,28558900518836120726619945607929030,383168099120271660246173606636245726435852952352791751,3070233959825051595825124318408,309522350427382521722150091,3451189146832542171213765098008695763360096626566829192113477408169302,231605383093061101534443977098848665503219187573185114802767532937924551023960,3763492480381156539303864474969,309522350373323924439932252,2535609513438380704522493205853,5709649621959030277442704766348045897815596383,2387032521352242679496432885089,1043088257294461254604119707359359972120899507960101872217776065342853325995098447014228041061,309522645521213711166446951,305895130138592277502958952,2535609513438380717724418383209,2535609513881012525482542341487,1747775317402065267490605270938613531843959,696975387951878086046353784803640063171961,85075865751010491825319086883372408186,4120019202840080170391631830395,3050406367162404153156858977660,3050387024349290319090063023485,2535609512847994848568916417918,3050387024349290319090063154560,462827223952971180708198306239507592027522,270830670784978366701149571,43204940494870398008804077116720979333,25151445730569651220407801617882502,23041728506159402168703226862935432,170161387038312338023610018908561218953,3819512132757790090,25962128096456822802563099775245708,28558890586300848794977315641630093,2535592584787124941598610726287,2535592584787088910602568506768,15543085437365624359075156467339109593339534540472863098122473949875891665978136632722,24339961183164980600127596876307859,9087618902005669670419954672147861,696975387951878086046353784803641137307030,305893801918969177816833431,302264220284781517201022360,2535609513438380704521687899545,10225109599637741990550980380364518357369782053277582630312,238184952586128548187151785,25962128096456822802569696576970154,1897367392932733187497677626040641796451878241796195773020335250835836176270532012,25962742176372263129407868882034094,479174071467806077403963278084087413874097,2535607094700991528149591104946,2476144861367676229619079421363,272040631477986096472169911,31288416254140858670520,212694653870081251430629978591428779449,362686601186334227162308027,309522350373304133230173628,2387033729982914386746694344128,35049241881443712377145271124762049,231612230393884469296067632706454088318161456184076285086356750969559418052034,9817300334134857454465179124899270,8544926024905223289047293383725968804634129627932211659750671950009834705029665873604654811487688,85080490189924980418096507144166088137,15543241090885115719953919657859760514879060252798135422230679352002194304866708266443,127329866736471703888493428210324622307310566139803615819989339873331982254415029663079887,3070166259093691409269766528464,15543226253213215817472505369295724713537784651506480382819737684704468797558073761239,295010370201167567222087128,1897334819670789278675805089714285418175610192553603597740011509924555142858710490,74445774203715786664649797383481400796,7871280268180495839052870839794097054446156415294616313336,2786699474257992892738245469839937646406422866932272256871889205710614564551400959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 405330643169861027427301200715908461712634897479840305017997673463843629885349241976205668733603435203959062060662910633458094669411769010534706214890408165051447572538128483956615247156045690815929167571053122568730422969237340952194445110397379811747878051306379369340215969050704310901787016032612769071323044194873549507926321595389221357423892613314158941824102213775731828847879601889308653069845667758411671974742857170268108791629454060533582293235515159619717627500036558654442326667655803155273212035565809314779121670668067406899986267955115581860877749773512107166025952539019524898254522090210328121426989647938357303099095480136888282966438880107195969118268458880303812969724396619540897193373087209492413861193326852392793712331179387614353147415258946677710070779340307695702789023961266043362904861725046376837151365532039005000431066412901071673848536910042058769624155010878020790514350030924069758208289517938129050915502097651014395955657387627754509475724598027341969301032995537855091437143616762086512340405018841451512487204001514430083317239009242859461946070155503331950359763937171442714041144530496809706093835591348953668137063074347301177541440183444983964105115750449228251953856949769814243545701957697068710309660045054814816708396006813182997772708182615090694130010692150499872990010243349443078776416151131666040650434839612412601993167011405949050685847578653689507978758508943242553674571843991684646954826783203888242233654069363951495875879599317073076846572365946067175629569504810724198989640000353272183062172703722587041276320304561493168914531967061660827564475549605118677395130949939473116102891292752040328113478413563037201893339951934306585424459398757805732198723677533915544920169183879653516430935554912105819003212949729700282494672307790569435730341624688373312593244386914531466559641941823651322481450874801207070002021797219329204391536303647825619061070666704465685947951134629347470399404196198273634997661239297421819380675733689372903476012625213056591671879710033759637641071017932172682932780770357081785284281957772739961372313938986222998621945201509045339075909013315133313212813156041107548609722279904063741248915618755637830678347461936262784143267981729890388749596199050078178947852764459127550830798016091807873686800710315796555943515657941351352648067441870771400911444011272528195623984977409426631597036346758747997102313037462495029059616261978890532659937605341743450508323100609681137877707997133635409606981988603111711961216861028081780741351382414585993056644855270485120643940822679571044210258348727702327133884547746466303635832188297881408277640333610917918180212746816406706784324738923362811414165083186781806420251036307120690301432503351811679058563904079991872345169368197019382103927721192521605620026836109848868361399124924872758494522676768305869087226050170693554212037709007333530436501821964050869691463491102590622290407406457233140876761506504297753276437487830669568613689401582923720646351143910069360728296436834915991149115199522846633959014105496723232950302215154567037237531156274497858913460924938569552965907417129512508832046556236981711833871413760053354661845561355014672150412874202730537291375725623302444430765608418)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3138931042637107399888964404093643820698946313427659988495,3050435380791761079494198992400,24014927624686742370886763183382039,3723878398533872664338930376217,37783490022612004642332,1897367391607597870808116454470785081917926925226025023522596822803404304797310494,231612119992907800814860804177546202390534054896442324023982678512830845460000,25962752021863695313052503131856417,3070196483124643542324197760547,2515783121436420671368144133668,85080409377227021309897261786757996072,34978125583382422363689,27585225986602111447124855753580075,24501794604991983818438259325312557,3179184781248305345582339825199,15543233682904618934241377567627673880381664600681415425604737436351781796983037926962,478752777568851908727479860,34388009943404070903349,3723878398533602450560311926326,206050948117026390922001538526141947447,33507511276721658901699567054593593,3169321147220955402031869730362,33832128924828120125821589575048763,277153205839998114361271109541877128764,3169263123504034417097611058750,2535609513438380711118757666370,243021246520722781740605006,308312391481989175639514703,22717170333585490806856248589950564,3723878398533818623346989604531,3723878398533818590357076352692,85080734133465167279417053318921101006,92085308663894293082304296005420370338015133736658,3050424500459348492647939055316,27585225980556892053241351174397653,3882326258719940343936451813079,642522233633134591756362534014346652163801,30698553024673011179237,3050406367162404153155515981542,39881383658228796870685496806610444008,270824768637645866464059114,37488323869908681137899,231612230326458268730123483484271519405458372447864582633117146028522181926637,307089591747032948176330478,307098446184188333862723311,51652612997558112591600,37635645810052944600817,231612340848787609313327170533761738629828249010395533424100161552625492205299,35126834603619243171572,27451944108493899013878,35569015906276410105591,231610794776716207766031884187095541017181304304226791532000667333131947122426,231605383093061101534443968117190130278703318446208559987667509158776048361211,459410703171512495842434812,308308554216915279507201789,276876482798848542256013054,1238086335986419210539542814463,372357417537512892522471168,2535609513881102575493447622401,309522645611327484350406402,309522645611279105838259971,309522645521233511772430084,459410703171527889005485831,308311652477198167364378378,231611678281102108886657896137210068115268413103122219732631139046952117640975,264782796915679820830973712,305891440501511969968037649,1267801730861713414372449492754,25475914766627096899858905237987091,3050430545678850495533756325652,84416119848346442007512543012532297504,2971186667866548685143282327329,1897368295570525181868584401691619125432715220180866103311951977293314991573606181,24989127030200700483504968248893222,1109328479248702872074074791719,4129922732009214690340228734760,15543196614056874014988491153996677207940578604308837020537594687913383653592655634217,10385752507535755295982424511913771,10142403258360396773352673907613484,8600633083084024112648552952438573,23122858178429835316226752189701934,10385792154261403704605976006795055,33831970449157917228006705197621040,127329381009959480147381597936734462684912171343793546618854975942049974978828168757944113,33832327020622881016240913838645042,15543137330316767227710520832506618024484703427568511482536329819384846980831199010611,20608176124192823071773857920720692,10385831800987052239343518724792117,15091123008167146522075523541245750,127329866662356626139255444734994220913244029980949928305347717079295338996531312022429495,85080409585220290722954977637754511160,249923746626636680276808656936198348601,85080409565416877166995646704291880762,166172810535768285987940306368754327355,115652977957319088488649421132820258620,84416120135610193864954839932163858237,80427868191265308566993721445680717630,57163132643667681455728475384666267455,70456386216586847059251190246918004544,67131287827721168169719828957738573633,1747775317402065271117677877687680408788802,696978712887878944851374525505055320842051,15612209517943605191394862202922440310777487172,15612209523925131172426983630989572082039037765,5575801602602520441315007444661238847437479750,3138925056327649805029766477900096087715775529583936479047,1137445807864647083870656279453923267145172274601893704,1248192555934793988723529972610682611881254232887861065,1248182324174529051580930222212465619796093981994131274,309522350373304132961738571,2476152119350389041610709868364,305890702577699229794443085,5397422868256819611862672924888558211942719310,305892915610443749014708047,9817716325513814121018066689892177,691534197289090749127813928426111381806932,180796912904545092915170873944362458965,5709671416650406791040807536877809832194744150,85077488393296385530404268844738584410,5709453598047630196519314090189965456724369244,1034579369467819038841053241083052052127581,2387032521352242677289356566366,1043088257294461238319421527721770885512293963922782060811609064295293716595978824658413592430,2505892904176598281485359751024,2535607094701207700931704889202,2535607095586705494857716998003,231612119938961574184848536174412420624489183921010789011288165098461953171316,305886274782577214113619829,1897311298850523241082976216004981468324635173668414790244492706650519020202008439,696982703249431572997200601909908598988666,2535609513881102575485661978491,46773717442707827685608928247306965964944897679229,696982702600552957064667221752793315843966,2357267558304572857429726273410,127329198788398242378593275191359170738688703434843651140719099456816690511757434096983985,70000000686420256951948767010282558417888504828574339330303380402323579143755924403419156498277408706,2060180080992452322434877005764,2228539926335264039821157900229,20771623972172532749552468957601734,2582526956815033651594553782005300897234555793023658863797272308895209839887884389259668061050015085460159563407215501311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 24252329054639970683945673603930237956402567551669177847459064757189930828852689382124054504441158950896703222809483837917488530915450957795343647319960611151747767320071718407021221837522893044864809234436342500806057879630156273201954036192181681033305721150074057437392954293965557105250720895369977203616714447441751427708597882092557714137011206541319003734108997217846522897014297075747193120681270156946727357504959574832770813343228065406767045065579955178895653643622069133433101499564483670518756351622791289454620720269938871988313854687006101846348574348724107903306497008143410678336208821646475968838985054808206692910849991804799817273971657006500831369219415669215217636462814853905720766064423612127363650660355473454966959606725001213491131316674821557724563168024571217268223037860769322407094767500284099888418494124880588695235426048297213029402258054856385750103202708579236918764965982092391170666948485857301787444728641024680104890267850250033975464582733869170903687880632143586472188899095790262655654135404270848559138629226633981649231719574973160495946327839084059036190035011861830607288224039881317245094698908725135202295526584163340740680196456016679100835333127464858157703964147472922946460613862638078255336156970794311282975787933995936658390585124916050653483669132478779970021135002990540680954440385513331618719304143564541550713842677945279511653431404292713321037297431598866864162331865107307084361329873952622735810885005275945908159848883149572234822157250514665520681566807868461766678551215463460383412827437380486641290234030232135242287895117803094245142242573076334937345448087010740664799219470253162264155405060449137276781248209052032224289177203907341005497727661184825831561748756404561923397046859962102933684012279223219265935863963529689775725798816682298448219660445435813376737979283810433084207208650003683156740465584411249286146276195890442076649686211304962933751011919222859584223015186976512956623496844963341259117926328615993639167075844639507217437085733689600164817562595923637938440180800976093090705340543075105559590402310069828870996721026749041203018474535954090062388393428936013516338893256807494313368966766550636683623286381541165121996819378394670856433793703362872644459757763540197627527818695562761253649595224393856818367619825359928387095043684389866028310425368834313769674242954585007672604080193752557204060969039289689069883360288025811219108756522696584301871741111085453693806614552388625337462638509057960257051363075895649283268637562608900381842735149318363880416612933436506820539790944856532968165656573323897415910136692426013310189895976600997860263775061313883983088645675298132568162728839130076773617415330469608329686950383699833114460339480455030374481422405693477672791083597609601850994580450466270476171698119832266179041755838378144877685136333562103747936325172723554107064502877132014545366399456752000167767454070687305798614042873902599252769757674316765403048810267533978853218600615865094512085791267669402905412825429718615967076714052028827859262683285467104219418347581309420122685208095361990640849355981719934917098234906731056904742708747992785026878318479111757241669714405795186697771413058010936126626835340755812672298554855211135024035586716024522349733634572576087003104411946441264174958637495335126724563188654706218130099704681661617260189439691600171497)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [696982703574187846202461666431055875580008,691534862065506381993547226121776928301165,1897341152050777287486536109953301726233585145780167491022373947634752510891925687,37488107697126567354554,37488324114002409988287,3109858921414614328486222700736,37191987108970669973698,27451853801176330838212,696981369477859118167781851935414815072453,85080409535653122602621742087069278406,461847149182795861154799817,1128483882054815427291976250097356114758292156196823263,696982698705854903083654755735878830334203,3070244840157428127491186434300,35420847241015636304125,127329866699403760990005882160133871022883790279596812694326254915123112392483222114443536,3109858921414632362679431143697,253902993706008952314042989545632244010,272038565226472660842094892,10304702164991035156725125017772333,1897341152050669444407853664146209715399797699238904437218003601503368428038922543,15543137325793307404131672162852978753809645022235245116939522136580646680533232689515,1897365580588749814923593099863297758636504403442417074029237662417173073843986862,2505874764828293120124231492020,212796772756690750714388917,231609027349935234913068074236597865649389367582874074390839081024605108576727,139587679539010991618061380283449617961382667723226,85080895838117053599132995070683750897,374784418923954293264589299,430393531643407235837731317,231612120127653227277428554228153331332994893875225995836362525884319875473911,14929596692195906993150097472233977,25962752021863695295038106232693242,3109858921857390249244943000060,1851340786573205404646491160354512563905022,24989127028991774663890339074187775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 29557240209863922954635609065072686345965626485574666284884572000996255844545935121677355145198328068497261598453129205085050867100464473813961539294188801085586029455085986177677536083599717168554584285261128160313068244328739155554292356133283376627492364409472986485985308469946284771013167723371724622468672368025826717232447369027573278858161186148643329947987066158206592205649993657022409989788953378921749542276863584332305203203278673408253332687352274491937339218796631200758771234024317704943788945932650456784069088874973203617978584966786760358678521889631243710858060357402441724947638544334874951289417319409679567531218233881846701532071475115715267101225927847387999633016080129151297425938807368908333757110158777537848369096195389737497387417870164037751169362541611578381165115636876210260987567727373858867350978846467027018401103253890287984577887531493340523550904759493514311610609626084055999477288139338414805301766533814382516672933411365184133212009698377849119835365500366117718950628094677170007194707219189139502750835060340079928592108382032495085192258790654880726800610762857698304674090582480847065694263162553490470195017269323601740260621796509707145086149135462633069886769967968714780477447889768702716259760414304910255201628561853502629083449376537684726286522077711658680519787050776056107319507457621388619035476062913979045388497428249265626781896741688399893308804410827808600880450057786594509290644026370452408059588903027461400996985720169634351645785991474629054661022189333730172211348589445292128579022534724744076178949826773738910630343639132027833363165004485648228737310668757968038162243111669114484095502865061096533704984603847200360040037001402440043600671583461043704323143385035448794947758135507830342034433905820376215829655486143372858064494238351958862437561873412824237958323213662001345015779255899932071333330378465335020889114584505918178251979379609853774701645133628919150569572992148198568879837003388698820895545328006205521047076114300037090107086333189391433529674356816310916141278980300967359987211371889549157402102411644735444634982693940821934518397069171450805687307131644283168541329834126280231484201356793448517161394002611668914214877985065862726235865606515304268467835268037184584875232069620152539190278118140404356015349140666384374069971333071750906541769519321204836542144789497803494069811070214451765062015356809607766841455083858402166875551327874710074939280441916374423734339263519435946605020891247850894053228915184258267669515131384229801378167096069579222556554077394544004582828710050212728663061532653453575122018015607781254515390388789407348339943771063583389001166128496201871742326439774658924769015102740389868065418656235575118760979553431392117846521409601803481832341426023745697766488789283563645543744383656044890744092358971890126806275535569571595759691349252341477107668967867618876928287205276149822384672350761568822556133209356585718277021169050763909941534278068)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3050430545531222493145038889472,1938418523693103515270380496212275793895942,3070244840157482172887079789063,3783299521304618261330163114504,63079919600645620181841024996126413086758209056459001547596303,2525695107773648283055474549264,10142403245058523408777011075523098,696978714916476429529413804364936370364958,64474454409112587928727811650118033952,309522645611292308568744481,24988770498633535441563695809602083,85080409565397534058733907458948473381,24339485790008722218605243905122854,309522645737445878182715944,15543196614057094911311508452763834812128694099652761466480420774094007576023232586281,85080409416844729344488270072202437164,631635859755516942799583328910709858902573,383169560621908991149091840032848311675872798493057583,3050424501787622185336264335921,37488107697126568403508,275666374730057602871632439,16771401888260292465008200579203912894803911229,32322569069099636367934,37487819466750415643200,25680461966938727555650,22433835080338885354052,249913038346299138246847882733287088709,35421784130494945862215,3179184780067605682460779094600,307100807313386580942824009,275666374063410497268654666,35420883269812655268428,10170294133398969422335840587630231180125676111,290175847388020042164216401,291385954105731089848115798,85080733578840223795401728940175565399,2535609513290770771524779254361,2971186667866800910915966476892,204720584563778265206041139599660458589,2535609513438380717723344642654,2535609513881156653874959262308,5709682301697571530745411503067556399972754022,691536851607124102752367858216502228197992,85080734143406172115689785660422922859,1897366486208783798615526515285769426215523622149981099656270022713006412048278125,25962752060549764298616001279271534,2535609513438434796092506743408,84413847951072157462230217870389256817,3050356800613450073411470664307,3050424501049698372592063324789,5709622378101785280891730205111419399859642998,25151445730569651220407800007074423,231612120127692721797456534843268900904538248845381036486951534476338544943739,213351478877943934578174558548930470530,270832296566752751265915523,2535607095586705494845100040844,5709671415981249186735233671861145111421199015,2535609513881012419926204785396,305893801648711407458755343,1238086333625235969100424717072,3451189147836927515677551334509229551832862879830361350872285088949028,309522350535453511024812877,3451268133060015211229443695243718612370328677728288633819971344245629,30830500685095895032000235791360894,696982703249461283558143451036508325487498,10385554437129469635138435819086734,231612119777154173746313360301692698208742029354532940399948317551912433329053,3451291170123817708114033864812274415277398436030407503938058224772056,28272963785682186342144277936483017698607107402498415155812072699459904487,85080734143406169754506539820304933886,1897311298298356561870715117295405368002776359990784716578459124343448778628768767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 154838798079393512077925026660557071349391887389794697632656400744243117844906177682033089270667024407815295514756517334221202589567288938295423709978029536069527552790000307609366317579084315818427434883351089397398032049737174755867678315562960275447433318098604024817365946924348468335449659316261140237874356169862760750268940726201879399601846194068837730154089732094439500264649114323785119766736866199344181738091366749985199794668455024537204137159395704929781099828459945794128051011200922925302201973610965512205998497733988606784810102590778164646828466315971332472640950388861430991513669089635301440218542890850802121620667947435541009583595386094345897028858906862149895485620939166982911115056615548446429857479682256323613913033241525950081239369495434836329825724326487675799538737750261587761532485256749104147895593779632398666626458168689956740456436841476621602664199316207744003204668799500679137786215766357690873914170318123527323339140623768479910166063957509883324683732515496695908852130527580355811187392635921689099593953419964876029386698402533916309176465157977291065840943633889230574407858900037398526326855092366004052956696195813237011666377728398403209283592730764192794763358963873934444783592838804059450288903036711435189186308692295129901739422553093563848748901905528984024576830304046844721565690625282053430049861731717468337238803123038969799766623530112815810897798644140669943729077134551737190875418560588426687345713094197655279683808370956547105710706479511809593837032841183255730014733778602934900781864443692867744336648716874786115111735078973215338069202561822220032220472594794707769301757688899855493793292352485920918266973651692206596709713939050088452302005533090404532574403900168790268042314456488669920823687973936492219093104335195811008608209172093207487274223536879270857328448519834668883046717108904925865994506432522682175180949346552385586849351246128427011082343941821367254803285724069962625329327214721474291011545546597589723224953124765793901828183043087659528206980868382771284269707486065261011305732052267593109154327328703481852632045227584617643828843342418757111798212432811222459942339120330350824964427337924223583615850363613555333984183316437999168451929946202970145505161189963582574768716640865292811921776427039773428189574894349820946499993273580489841906739647889978236388241209889484602091531665343960453312792458429348045426621031851999657356606878063345438614974981172612933206829624936269322598353983219117247356109369609570585199288921786804848496342886280262631996149590398799158444562509510041753921058361706247259190502395112940902085365003476866758760204959291329053624975819406942940685405162336045386784295985480340936893321456381151182702248832499163214772431938304082167518238183301826926176897956546319171587113431398070187982199373003750219436610395691658016044222022951283525563313777852257014607992497669260098798378888099091603964074739866037584898836686636419587501617229053591839837600562761987226612224306606720879036748997279503913268142850602203814846473136325830395048)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309521760167611957567562761,309522645521213707139392522,309522350535468914121024530,3763488853161210035821708485701,309522350535468915193947207,309520579431803452097078344,5709671415981249186735233671861145115716166729,51426725787409277652427133629346372727945494989388495202919508,212796772756637965832397909,1897366486981900704275339707822464336168237485500926993353159783658976943472026711,231612120127653227277526639937848643000811329767344057453364451991969841718361,15543196623104787446235069207677683561079916683161151444681235405238254751410132264028,1897366481570297960278718602524599028601690500036488713941723939097715706675766371,127330109532985433576309222003521735389389268695744813863536580218426875608455837320651882,3367314186239072009213235209325,24015403058946036005546128728761454,4090275999424091667344141689968,3070244840157428127488770417777,127330109362550333948201663830644246443336886479729423503448432571958907856976636158059636,290413121579003048980284451559748003070365975685573350682178548109898404504695,3050406367162404153156858848376,87698573541275432341170616571976197683294118388864,253901614928078610926510178516451566722,1285057764739137986846318266861391209178243,85080409377227021309897257387905950864,696965421338087841423958048743962008528028,224881454268557395223291039,102809328925642805667168088637418474409215767897847211266682218988730440686748557531505804406067176622,1043075823181263570958263274377480511138099021592719996649783366331530116009962151025563542706,3050406367162458202950262367412,25962128096456822802569696576971957,5397411977224071864475331841225215413584831704,15542774155660136725678764730888402553259566469749746442049853162746924838730003064027,1897367389840144147989146593159938519384961164946383509370157913061263941024261407,15543233656665835163160552297769989596892468772884398227143940274510580225751968032034,15542774155660136725678764730888381594229381080893677495024438881314573205340581733687,85080409446566170472139975737039693113,3723878398533872686337485448507,2535609513881102575481635448125,15543011324998991150066945720518993069717263752379043031215455073653638334774256772416,25151386309448208262037769114920257,231612119979426176753934313957045803016086272794731658955736064797652032595371,156178318120291710816234463495084495384598286394072735954627826538065541983176992026207669,1916655063575693999298098441904903649043895,1897344774418853971892009988454521158415010940237503377224554061004536703607547321,127326405883167840056760429153891927252888490285168495340225268500136504344865348121667002,309522645737417289002296763,85080895838117053451504992681966085567,3109815400085126236027799643585,4558194811560863174,15543226255021583842227632669448956464595783648326828446702722097149183219804553520583,1897311298298356533896333585313523144139039178005707685361580341289561429001840089,12750435736149359024038718165609739192446598852169661663957054078405595035758835240983906979358173,15542922378580838641483278812255160382480132675441745735180989793305585146308559021556,8544730456022310467542888693948932502872153944413460678492255609795080954574908351415330994857471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 38548126920896159950185801024761695971398899704680727708974213214847379742417614995273245414383084518104581073777720517509557525151789379556817619538881632827040575801160864585324230137071187334197705983211919627000356039023074811335621695675714189152996869050539086359544184306159849467888528142626633165368376231892734611791407012784469142477750965984615062062428330673917505233042577278122809850479540745741085590256131865166766397945111418379442314193232626937371972428346543846295960753802406879769818784693943854778001138105625411538287653438130019404652699461821271427619808726095943234597162484458580023178639030228479040742203914649122697267484402019769073912556571610712704251691041630393651339109474593871638510857730672046211306194326452909190478154785388649042827007386606438835846652402989215101969391263758869672386622782788924799919745053800587616564634174680331802159900304298979490403133286334086296938750492653568998926442631348525007627833318004826237591176001474806414917071241879855382297280520613210779459708985522600833234174522800775106735842514841831205122770522025816917769640741280526690429264114607989819570316011423361420329091517720760623050638938068132323360116718399927188487158120921506347475311567145673982325203882193210999621709814091699692949638205426616114822227848774123284810195004959983327704930539093541454058449954162114500484248738471622895254415948111303619561904234376278181958461023672668603507894344203579376314341691740815164490188342541553005395711173194157688969360791195320894899907318197274803790404032688032353535768487907900105607631569220334007814370058949916602786939909370432770699400678142255833538159303990712741311377612522500983158361768410396129836479537015857911453900995605838080778497259888071736452993801340446278464947769652886319102383786494913962360286758425267370217051631499733503767470011137031139569979304820771256041831471546028074538875612663728399559384692334686805530849037039574127987012928624322489435495850333730328182439144439767588955976356775021926014048347620936035093686807336226723850363932097915216357020096249365504358391103363367577965177847279985045513318480655453895020190704090868214159422021838387351735966486667809563376561302777548805423050500920721738492776171414778039367619995165922441410735309712655404430648477514350816847186078354021339383216308055220296876929823445663762233274490430250778595796341511096554999049303358820369164613141289596632017120506805627311967504650288779358805493956945997088126370541035352017415398783805742560389221030972451387481348215943259244219218947224433030977964949147697608387309693655511679991715245813103836661136543159355891710557868938160135498006552153470426624515713708787484408331189233095188724952542969200856347802209638786932554361026913705965992889996256987285031368910576964343791792021773956266067389197532488482597422430167034924294258289412036516744088210072210168515485217655106350607148263021413209783963713532886923193462906934067373584197000680385318904)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15542774155660136725678764530021126057105582501462089685611544173913276743328450422274,3119687488328099291270843737603,154188903372432830008832630642701050307010918035887540814952805286300263766854825274451476,45749042318667342390806,2773169452988929417928004314651,15543196614056873853227165646535517233896333113008495628209745416804315187107645531677,24015403058946036131662312263231006,34683914569881133917727,3783299521305122741461758977569,3050356800613450073412544407074,231612119332311762528345905745960363957608627556317618162107177456648854611491,295010370147117773816505893,1043057916994910945744981435620460568758533603018332319431161130539616834822619740624491062833,12549966893952341645016497505276131862107591780612016538108742741362599438562510223597858719934002,93547479546852249801211260134399020714798928537147,170160738060650326442043065726796080701,2535592586705838537842411218494,2085401890600845362024164787086455087605321,1393962748530174421389472003184335760139857,1393964742453297737177002614962147699369669,15543233682904839345221172546526157357348291743895901513338098091899790462382932666161,25962128096456822802554302876919612,573444107252329741250160190717540644192904490647683867709432983697264025117853513359970398808970095404890,127330170330367304283826930636226673405192443068248146416495496121330541558747226964928434,170161711725256071432739574825944000449,1897366488086234051177111104889383029835045921996453253092718161239593465361737667,127328955954783097426706544988015645641057197185066796288797524129631264170865567036516292,2535573241236033247210413991877,307088411101245885639862214,2535592586410672580881691355079,127330109481140433669533857737708505074672370736694966391703553106767231742280498578106314,127329866699413713308467113699786132379086017371989597753271202417833687457363529198118863,19797969284462789789188843414661072,84217697883153694872261127879261254610356853472759187540541548577662486810253737923984892421590656987,1897366486981873762429222687715937229742286607607398914791561029073848172180056030,127326405883167840056760440676643413992496909214924702436394572523633738916863887152457709,1897367389729716206440497523512144188935877316744051277774517375658542487374309366,4697654126610985107777875645015672801532594655693341279226374881445240437784446897279313088294022487259129853,9710256939650665485040079233935778654852840801696936503295]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7320232714845930732045252775399542472721504725802382165103708453601615914292659959003434794836705436087014760263023797643873515259127824314138394661979134063764788653173574238611729188380400846332067889152405184682953114014799313153434952040939386555771153056537875853545310275208092410125368798013408591413605527312421885157849994973651501106803292447635938343773705500440063255781929617923167785226141537077618258563919903184953994248033251406707951954378472303243408759809914719087195408736391892227042745595892520002118226877146846145593313671710982871092722592869396682281050900624278003051568197377721426594163887961364093484089077840739031697792017306566773988033726316262573590259851016584423062070163838741228852050619174535579245171945813181757153963838324951154280013457470077354124422841790580354970409827195089185827288934402443132148929136310094930817207523052883726864707520264730804847580659945646538899165448342603635691732620274935860590147717393942920175967059343375259762158066352131318665311682033705304368570944965159294433829742884824940108354092879001287721128110754290771039169403173180720980685287698702664813662845033177299692155451443699768987710933621024101555806454472928278703909743609379873083576026441951093356811867529458164268822539555167035020174763628114550182014825235964651395744257467748731738216286107320368584115483741561759403343624733033230957043758907745261907455849679879929253014678970807842893447928742053502993635100458551232247832944840459489908795613419799995023852396486133641773603790246266034634744884585586818202493738156808686927760451482564369267279121833945304774935926001911662636823026422978362162730354406641130376092396418527945649506563866197442878135407804641293857388423903802582590859864367071663308956230693282723841340360821119510336469482062157436262195974894054707834359880070277452295931346568407455942467024954743279737269115783728866071286867966487562307600704494265760380578485652519153516371942997243099961386707308404408026236797079532589086157395143524863792110244751982712230046241590100608570691202791501714572891937745573274151608282513402603763962144077157136833684405842734598182404806174735914369795428686916514823557379420525968396713432525108939421576478419655054770184010188988160029211812100768689548904893352934716200939012281147903467199109350220317972386875115843276645229330109568840712284441135717109299780109413662306360691684891808335060324974559254676946608785036759344455379935206055693649214313064080638879244357222244039042965673449019747436146528883651748694142286947829568145824147907185139135277713280728593164452917229081895356087381654676208715228681011255516959001220304486778644432028026352363682157790142146585007485530339482493076370677042170518733000743905149912985980378145808538638529285077656164704195062799837980772452357599004304944673667733601161443432143992251736814566557672227698421789627660)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1897367392932719646633443914370868818035680144518542665202404257067937161297176762,20771713137713254626872941652388040,11419370053895838366797712937086095273088198954,1897366486429599194066964489021424174539070509811380820160828582652709440746072495,127330231038763853957966751166640459782013894832470880311889985472592101823905255515924925,1043089252669605371004096143999224869534145882391362819106807087032750632834305282913300556229,5871929901315542121388893193911104199604345160152055721491031866368397236696245480837863355488853960623565271,270822702007711306288638424,8544987156377498198439076193487403861000497124532441311001171232186724305252252707944283505600992,8544987157868982188559664998187442938392421288842912670035089842545101205638691758769663804090861,21156363475812148392026472674889170982932144995982096738994470303383581615126662662406918645232055184462299309477715889039871]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 421714874480395489440450505806852197032432649707967516559218416055746881833170585963424808692622530232967362955824385413334252867773805143678581147316924828259834296088963140694436782775422264879082100195278004018998877999393303670809943547561897693927702338606899571254437256245444992848296527436079199365393549830999727481880337564810209783090945333055469344960416434391107044263909874638683134460112344268256411898520439633938760992062165666216620136747058305622296324413948485438717942897162237230106812321677278689030090905031855733724955164801412326368524209947421310697707490441786163467711162695458547573736766093839550737238683207871952921569876925759177980381105266637018279084326912537918887883234499136635344825631702598848128431293934105749389163947044407626811105302876772087970767880362901041029632595566354178198579174258168295712914467341743613350611789842257567679095011874336853126167507706576398186697219317514077840044331134365724520989947767158633585597253412849554952733978117962671422466853789391297502420087541517997538044512835832142190074099775724826863465109503954106254990866785126347435872335507935150270265885756399075433538106231870508135838229495557346469288380003774765848101166740709013313170913355074658046411982938259246724443500038274720983628888431710797943246988391138117958411319955440810814743608970467724394898325156843438639971977890836727336536311061145319741634691111543311092890750631659113109467413380434683146701893029434082161736172785288302368682258831318072660376478327135630130310042440469339972541179329148071493054539446804691785486549016421694598225109607678435247486302726469757118734016289192156905967880224234267036075695860029905238216488300727933282195289657588406562800620380713322031522859232475860069541126292525697937915704742270331511555869720019639533996163505988393318938233977883026265531262758324536708770907239005296309190039165506635225150784492346519205061821690619366583815140743063618160602828640865266026061607523980391878657768624243756471246351934989735739962786520356117825440500571220127360650198608969015644904764037008169346276701295803883533751951286951810316726809433009230468258603592449382620117093911762374223291638703904682852493793019261736411181762818014258103329867351626147914822897542467455847523226655774958157073118875303478214500507844093486716689408022375771213832214232244523103669053122241442168014586900204588998129319402709118936814789072086685910736948828285352008833192696014074153809144604666928889684726177472767695009191067858211215630578815059769392291716926226329229167999451197195494162934618230642402562589805317821235869626735507584788104989741020715066342945249502935018969641329157623520207697876153469309064239160024537950092371642764058156056696651413153190614153403787595903009687793145400629659840)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [231612119925433879210389285166896516264923100198064613744317207038568919116379,75533788104105689699129985723661763881770400655179954661435997,1897367392932692734412636105233639589767280525583668050815238138037361368544226150,231612230582607378739434071578475197514121111391116652428434668525213080005584,38483200980066882985690604477471114997445351140600427704080319789896363478097684974783080828481860273177315159039]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18442911225326623579195632729254592153613940184206347576831712717526989322559516338396305650549208123524061712963615557126081178107942995158040893566238192088082873979109534341435832236858725343970691854228509711601217629847248762392316498722283802699131714461350496355488177154516271257318829710931329732998729871570339552658271673930216358714045410019220068218105998545287703936068149658161793319457340743603060485612876480886325941686643896779485131852617668331403938247183690986483762619698640512838711847712717548849400739486759099768525584402218923171115613851829412538652748386328245467207543354187281286874347327306138720521723659584961101807550479620545607308799271568809237829962441089528918184925319102779156448136283592224896846239128315478107114273717412404868198333474424661415339971585454176311776799734142678577368632587386744481079901514966657242542930754813891984766021128848408645995466757607956992129652498883892988984320261551065019046528128152294804235122107026125170526658597417254670301475148052116927353862905852761261538416502911660707969064907762305809230194665424935275263106801993266784620748357382897198810154912020719165438219234798881706579938936155245145750268049994442359095931160861377800551139721000905354140493958494165593519940028010339804881823120772596717652635784961167994756350317156612458195156770138980686808450662362099077059992778599769955486960023771990180059654376801436026622176099373736220325202383430518505011788461667688932055455182462603287162713812056223830956098012055778012891216353238372060567988603300170725087441641148162884126690643426376098169970874547921678857875325782297074273551368177210480210354157866183031477638653724850476937137882351587991907643309665722521692972378491803940881381264573815332358474807740836128488539976915770390569982018613985515238322603297206391087382546140627151523347641329885428484319844939956780834769643106039841942784447049714034366304162614460815153350493190830282281216491923492860623846365727270061227686918003156029966253504923442622170827979982023618718623850251770790889779959102250709127908157637153803609920160460345062203409027192022020702714882173181000863360759838500702304380771568495454356144754164769765838375368493480582549152520575754413344488906487972861449168591127374731769983087673636737277465850075272998623520271399012726857484248883359620677701783166415828218394231228673711110012971414645194867604528897564463394225353471264711444419758724884132953318121794789004871940062187005290617296064734016628806985802667236458771722216492901298068517264176066479112875425976762264172078127419898635927957339438206291286052017907740549767108908390858219565454795254227238309423590301775709429618215265765230634429970019987976993468606656732749714070832165894698346902996847131378472)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [26043881727983903277318524911266825,11419370059878176198859477868888574416536415243,1897366486208689391076332146546911423585798586303853853105661249301458564502432783,231612120087265963422536873135713863364164795489280236645898354722066473594010,231612119925433879210389285166896516264923097683016107494863946883995481845019,231612119925433879210389291155034635058648523088183379671199379164307313831315,25962128096456822802567500238171540,573444107652868053691594875166614403577979771843075320033934228905226900521243636700169540558037766286847]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 24925993031979814580723119740596443782567279635546334401871622885184091179888020463963118634676740553935774335185854495864407361048421294652357973941368347597679772568188317988802153444693879328869386076380556301832594797316525226830329560035232409055521913723568350281448622104538083469776426816312131016557522399373583186927865099664687875969865686174231138072200349966215973542758896520363424119096601894179550178500498009568138822006186446231716055552194273938074643507850037541562712425936432029705597297523526935247189786834372367288443445898394627219949744557385659122533804353525299946390390198768606988120603608748028975340305697954293017812161415331180351577922596021933523113985103267431786831838744148499612875531482322807197995815842711947433903491012454168027948093475871314958929132072181096039567477521477580660426796404313707111814181214266863052193142049911917947743941587167942087110927028044677109353875042358774620281119026410331388737901919294768782653440951588269646098223397237463157247632190980897033847793093218343264224549043559170895140865210131870564980937975503854135958051534491492914714853320607634812340122579291734666677663868098970804951212150963349574073466703968920722011490592629268565488456137127885826155234733368741523136970258211810026781068081456530177826335976331434719622252758938157832679832173972731240661701492290714634443493458774064394906726745309995474709657341943949913705102172698447478601703122270795945254591048503807012167832079496931392576329973227255174382423686843657301135465347147576305845236177576584245120858054594973709695725047829794769877534056775898544445773226825464264992524818537101079596605830483134434148077359306793707957984842871481579977138161667779177251578530555324336048722551166378056274054184135463659989263313144330528185172785221411888174639846916309879748292616374643960720925006472777736889789290347085629212658286102462699461062679930120325900085536858217570610722824319661042103389734169679615234507408067266234993777966250611544832502236090396620072961410539298129840663844425910108805085356452893024518021260127932430246707045206696815216910101699806423104972137620582816385777358499873586476704282890196894008684964929151259314459377582736228675432477464959438127825839235782066512855106681255796259654640937732265529327996952116196366172156544128147428379054356359143153157471513935913948453802085300536320925226812339571244961418356418110297371421250476353554242049276442230959103131046137642133937349239463498071357965266812117291402728471849809792201668593346611632368679074287036690713207042867049111459879427985278373125519600880767491488783883302893135778797237326732424689111280716897815412712188106053006181068009815260149572070315209555479799430470105667117468517417872093877906644822730251496208483672883696945542995860)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28042221911050895470169,15543226255022025594441978806536148230581081039705651789663352576335703460144124702298,642496313687226693044080369734933701209692,127326405883167840056760429153088973197157058190726184412508550992335398109031603823062621,355546171127938233446531562158314108331203512076124538576239006946106586312286,127326405883167840056760440676241679604157377849646309208921990897339023537583659258424928,369115556585436225097731286964021551346325991507602238150906085178254069509729,358260048219437831776771507119457059985081930445198435272206936677512213605986,362783176705270495660504748721358931385600289221200019804998248552821320232547,366401679493936626767491342002880428506014976242001287431231298053068605533796,355546171127938233446531562158315937144770915179597484552532149552326749630053,370020182282602757874477935284400096812862260159329609081171204947095727517286,359164673916604364553518155439835605451618199096925806202472056446353871613543,231605383093061100329142262408455857093339119121794476290598708034246898036328,290413120931947873520772883093487285799648729264068112211229647262732075085417,1699015330668844563787940464574097627996444984594844606627231803971889720745041699497016766058,24832019504028528757594662256986854691114269555200138712314342375853528171833924464235,1897311298298356533896333560805575881733561246254321571495778414953908012392328812,127326405883167840056760435738924342467965472193297949831546216583585466859010368374779501,355546171127938233446531562159778107891580029320483325801680653469890636590702,127326405883167840056760429153892540299002630247021431295807073598216967488246475923795567,24832019504028528757594662256986854691115875225189316081909823708047670375329736896114,231605383093061100329142262408455857093339119121794476290598690019848388554355,1897311298298356533896333585313516201114215713392456562906435729329581761864347253,231605383093061100329142283363466333143825160001699148179186497047660549320311,1897311298298356533896333413647089284459001841118612608126369513649472176403689080,127326405883167840056760429153892834574067995070715442520127397827534720860107522210737785,358260048219437831776771507120188479760767793253722817110878622580061422661242,15542774155660136725678764731035573001880984499836314357147766233684936275068050419323,1043057916994910945744981489573267409856902541592902869323444559068416306630292691656470900348,127326405883167840056760440676241679520344277453773596690669210335716447270981360710528637,1897311298298356533896333413569255186770784453422212252232909611089131402598592127,35420342837857370812033,56377825827973983317634,15543085413842484782696309031628075043208366673861595477276514318405192098085194968707,9817805463238320359483404221984389,3525799527258447132141183708806,127326405883167840056760429153088973197154500429023716369217169582177211124619142852980360,696978715322085013565819142712830771113609,3451289533457664835607845860161063563498132349003912883933896250404492,30505942512520507732433790361710223,1154338820309295081976303237656927493959318,33059159596418252844696,664292329748109851069134687919590429306521,642511599809138600658772494793726065520282,5274040582916588041519423011204763,31732093114755835899548,252418841650953496897413653634951440399384931983288411228597096189058955226781,154185746061189519204894175688838419730719317027279881468160969666129199703151592272440994,2416724952245188803124070231715,1897311298298356563516219674595654936261915945521689872828644342975587667656519332,102809328795257582755975147563222072214384990132262577290379637514762620691463611388075752575568326309,4040782583748739252703300103848,10385792160306032874743317551558314,213351479115639299944514897552012357296,15543241082743373801799442465116466174619549888297857699936277942164957446324213427889,43843343983960493719911884208964307306105737194448950952450202203729374899,25962128096456822802567497016454837,13782557515394930856921111086238537110953373372,25962752021863695313052498836500157,302264220284781517737897663,8544730456022310467542887920454510237746389636799303506275685640438281661250134507412755606286016,3070215825937757376390993784519,117293357210999854917371566770408546053755241869003,274490611761449387114373338842778414799,231609027349935234913068074236597865518683720057903389201534998113575829515984,22433835009961551113939,309522350427382523064331989,274490611761449387114373297056504295128,84217697634601981398808878631949092793757523962910006512136156172277183784071423662230187189567958747,19148892559434359068941996992376540,37635321559668350365405,309522645611279106643570398,127329077408652281636072460902368051897155480716378636385693366851946943505856855049940703,127329927355912787165140009191494321027129377418511108343394446051793201842347290200551182,85080409535653122602621742085994852113,231610684362193747576639581678394492506835235387483418757582415508817188925222,25962752079892577376412467714371388,1043089251637236407153814447912624555298339575561988957008446859310091453695064727675133144912,15543241089075864352526492492211805214795097716969069208220948922471610581828848496570,302264663042668083249229755,231612009551412223895669968788907419789843498913516763019072618355131314778044,231612009551412223895669968788907419773472726674021012008089830962658563502015,10280480668286374682471786942376614697475388489100953376219047507716956115075236033899932657266624,10280480668286374682471786942686662313679472362869898575585148517255470370752912415839911824994242,1897354721436126942399504863871015419943514484124925896230898922658608247235948486,754330691791814218251819495084514460463514874708668382,3451189146832542183187482681852931734395321859430863568260585761976287,696978714185953157066639443543866603253737,4697649646848094240441655437318040399144565903750705156908703308104154725455761518041871984046681431200411641,6179477024600646558056071021719320715963364490271184039935]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 73374393276247823832003593450817696192416303672480652284239117583094172339924907595549440375832418223789591463392476777762773844241342428609703733366476197291883390103709416400456883014874558868971292179457781799605736926663044909850332776771721734514337880246269772109489219584030903096350003137920589487896004438725050985165930166780895333323199117334785880148980930068704839862123341360912365473363622246571901200970119593749574545397650834465374762614193995833881915759026370501885612965622775495487219477639147806020158204632339759426973240122499321973963461320294964798413590142403172548135694155439092208066725965512701843604435096064248393360226314487287660193421066636884550338673929221433676615908449699594703092445913813282232029993958134899570798216461191198596850362739552472186897958045632948711611527492228446427610747521786053543328770107208562778600789230098137552572968187494392132149210167776645859213146831158001098952668497081023184211168471318778099573357331751308629599978673625063348956109962390417146632823415941080553624296534099673614850641497599413821466233396371387779474206192301502257084826027881620657563437611293101992529581324477437027901046234690009455204701387541639685568710076067985000639321115963439410074925211723451181934666494286899251567970153348224303762915910121748810769902109477912281963499127063213142564202813976657465071823606091312949180816890549938505412663036608852280076227102155731028188714218792298379418160182451985041599876934885683935597919002229052786647136400763246700470828578691747876056554360956805487747464816384730446305717207910300690404171492791353566319749162285875313368692570113780990734629388759366692919202550755438619680408225707723796237551900739721788080161785805417062450847717644616665391041515924636883914054411390802036313273054935741626082407724667077129377256942286839143506838491920122491497239554930505070114123473875726719151523468330614550167759053384919372319423810377741865387296981250915692928564851935558425263871099340076162912925040637302797942041407379085171272759868207652063225042040612695186924256110227535595518763354166681351924551370642309946610194739435345900106816120410522124394944516153659439541393215281296687212713351489100760389229916971962994754368752791116645983713527407842631451966319575278308982452649805829698036907746928392032569614775981343666090139026398699516433814657030525887309651401960280860882476365864222468898106575460982543774385295059631520304302796462235936947396979050665356234019549281896694493181127903605051758753570779858361838924131563349459218890095043625822042229376015633763045839403691792232396753357358644163572763028741660927640684771192939837216778859877576288547822006290193398165053466036147692831896479703150667197599588791751254424731136025223188243079451806980110151873808553991667906848880697448789082145611765295421138754845272247129427240992056459273483752671329172289139614712982915529929542563298196160861133593669072570652716348840568568833057906129370320878946800104173659011767229156338563310535293576529724949853987469004342061611989370776473142567285373377131148100520350310076556347325898949547153871275302565492631347799132933532990735823465)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1897368297006331097720519103053198878313135961593254598243248380867398861220392974,1043057916994910945744981489573266807255144925399467784081028548589679246821668796318236225580,231609579934539697454699208047340742151624412793944526694542381397683288846381,138856928720344210443661032259848856469732942786612,2052668318001184734998562443533142901829691,231605383093061100329142274384000273382757630801658357153215089399169150038081,1043089252426756923612899908163055019663041156815863115591677542460353711720614576684778041417,85080734004733909713259055522293526604,1043057916994910945744981435628688694833512128990304952084861718537463974907725704333008973901,3763492480380868238555748085899,1897368296122853573033783393232758517688527893045277850160474858235657490311066088,1747731447442142249252695153014073373897198,1897368296122853573033783393232756690677654961544771475654735776617818274269147637,20284291501025963645207691471434232,229721881895335532666106362,7578413829038092941094888557435196761390675222298952197332611591407959421238815474233089150168395738731721215]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17732512709205474034488026340297051969211252830912205335845846354974004226446379539175916915099828492035513628238885246431424484120742539524234904510659133087520159983870469918060867620728333288395271422747916977343048425749574001951382803832166941007412256830845094377923929441665050093242964416259086029647935904931753575764078448508695752906017618137233458290681071445097291310463641454607108954503768850842938854996916825974494621485766340676181815612610786255631221769096504162465043382959544408574346377646028504619017974893331497349876953649003646687992150830212711481291659634596319020340109630760066892592534587286312110749314919674928997433555532033402405684558470450350364851919457983341108341539144027733037757106063629203580790628976419891352806938042860477102424481686342953588309155228549385211785247445405320463016610051560812257094708787675368186834638175188132879360157837547198292234363805665185864376881436921399530172114473098821354588987691373236043626399100105132744215679759610255121960083153954072187957590981375640396383001441177501073536745871414808227554745551408694907134205728843523910586998306011742223621510759054185611752661626359806086517702295937280377274594853177809120866359610057094834810734142781556762354333358159761831685808113816458594864616645201327569476445324622845417256724552830523375616922883502836611570560519752633736350295670756999063811761761657771388395893542384865027122230730194803548042742225345223797189743452417270982750415817719225234310566930175873315715923313041829923713233539408538140158182129008141207827413461824795788648142897961263666918148062482151249405766089851898301650079966345110039118942468288164958020864076941595690285582056108653138847152862025015408733297303518146208235718524799033451522649753897082252264482151291908322397048306065222323377353003040369037368704439033804066299646954356661870573966540945590086652016552895498580318243420521146424334350806131755989951141002466052772808416004602420336681550876233540240956731211131012926660275967600430024706638165435328539606336897343775529813275100215468298294026153783241679003060614728619069872612178462897799828128457397350390482746366689793390982090180877168326731216027860468111284807388850303332691577835903620750273231681003597961230011934428830325664871700180746687647491933220880965243200395344111385301587439151817008498452243561607780344160020705030006388121796305627581255141204802665602333663190632379025907718502772534856805940947134401682354040743913243479457635597048520962186328651500619500758416538040187939994344108821106465941443359696633936839073493201145126955531330303791161561957181169349307878113430415390191167950925644145521115122476251183705251219092764639406599214010337546733501885124841047829023679518880201288263817668451045183276945571841324586582872165421424810234938291908268594075868757136183022532055054896)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [169496853754075380578985715725434171913,32026574465197689418353,696981374021574484513539423709198587572850,85080734133499023252970383310095790709,3763492480381246578311063057016,153191099588369945920583411193951805284093471935889828555412387176726449373236253847401110,85080734133499023252970383310096315057,24096770406034376672878052190073525,10347230263158903122546631370775301268581108701299490561656242533985946097130969347655838271845048,127326405883167840056760429153088776998813153609109500798914303102316245837563742723977913,30830530399284500387288126004835004,231612229760240145734640915053735386799643069581332594806776867093641006330559,696975387951878086046353784803639258034907,15543233627716708547447843364433926107100959796762581414638330447140074004838022558435,28558900523671824005078462306890468,28272788618431853854140807950975193354447565464647412446636912481408037648,231610683769058464648377058578004812004823545425405993192248403644849639568145,526859289203391141149380447996189729151819044812239636,30992789678531565876379096182633237,275662536672268804435391254,3119749143987603480730615821079,287123632921345231827787419304745284388,3486222926243858164775181660968,15542774155660136725678763324425241084442336643353509784404920112075566054829163950889,1043057916994910945744981530023063652293369352373695753125199515221142801045375350830848193334,15542774155660136725678764731035584990581413225030070733096770582522523668165023413058,162183666145628870042725544627421131588,127326405883167840056760440675438137052173474191114289476148262989134910503441498273690447,1897367392821698569802669683432144847789570390897407652140083707719886320784290643,1532004245303121906819791741095046328817899631427243302304469377124439467276930369434467644244,1897311298298356533896333585313523143826828745226278961380080285472484367918117729,186766351242962945871931991230641746789,15543233665715736782678486115946444318980968091733258005090860047025936451277417263987,374784418815867903013008245,18700085398970940664133717186590028536146606991405760548461957011526761792704272872311,459410260377588336681726840,170160737931887636657019356087839110009,15542774155660136725678764730986536153441377652135133554119920446298512002209187836794,34156726653449684099918129865208700,1687916195096450927521076196548951912756093,15543055798209944908524657699975806907134342186709788285686145368037677702598510949246,1263115496426969743432356910225008411657194484390587978173899727015986446956728921686650303373,2535609512109836822241314648991,22067737056437418890038610371982240,309522645521220304209163169,5575845129499955217119592965444156760850903971,15543218836183038537777260022224662741427047555701913061295961766181884938534595244965,3451189147636060260140062294335828793075785696464944345481095892874167,20771683412635460674158075918201785,1897367391054851505024285844310289476250266546675139203736309563998812761393902579,127326405883167840056760440676241728688920419580512747809227351160622711974590894575924222,115655168576413034783484943278160131071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3463864089653076591487497277261629347844753690765407965503389091437396995690207441896840916626941158359393496073849658702512620588387401388455163761374169269774511751061641907635683362931804038288707623506353718527206396188500295664723659965982175596593268127942607312111263803867756622812174198632588623337890794469015299151532511959514944741978454941388131538793092880932895187646272235800533685639357058868792275584067116009644999276942734202204192876529007278121730492707863544872567348030381005671643962915651836422499593608018707677333451321164225559542550099327447690806912818862123456424709900265541055711512806682145861600332823108520373656384563191323606965488141015633194043407151708222424676898257550432610670655625147111665403005469284967913524846898044320915608200599175759605683825948969251185821306789307436064949958520228093210964080240444667977411467834684707504105193806908749999854697158615217163959867852476033484072277874725402401533387019099352859575689304995509079544157931657894115038010522527922935251083270191838507614241197272855978194161938368335385201907748463825203290225436971975060978229249909061845228042375425368888051644329226220376845928447580808786102284722125773451482066646246078050399891236839281230924599021159235722663666535310348870468630194073410896490674684322283598087532844303672665982702648539236324040716492267219343902401876648728315526172325634992287012546680579341282276297528210191184519528046470354342820692914850116629788894862483079063773094019054369014950608837692616290957714503721168886769694872943782328442629075244185931658342196663585593140787554711153735767941279710415040443991575798050741052714115898709619443781859451080669851139474434319720437339466720764985658775634102333384083312403050133814128665851222978937495578916158151263457249312766244018250628121855618101494023858078989119978811931370811308741991348264771171803268222725442614339128510759830189476033435407152032711805042680967077464360718471253410810240727018841634145189223264083696157542900784466639165730867893744061416611983078411186294134429812183364496092320891060086213182321951753366188035626445656372306220917588439326478675868159072151575209929111770272853441446736377718122089604600355976734111269959764537823291452701830973680072016469049866954188670375151078803853129839526440134281274321615636796964366669806531755730078000246129094188632742502190162145572857198472045494268024316424185870323761453480833737677843822908464363360485449756332126976143827370970065619272553606818209258579335263123781224460881832014536758293329749135432670619358666980997860498269416930932329692112284284351841647629738874652515176044931310634664650853174869944737419217894275131280926970095732335003778133148504814560415651778327560265930365702236653654260771879179308900073034025454638104732309032226574813705201110659922221823941657173823450381954558836430082960973203321667662642468055460427955390702879004431463667929630694680268884617018301930309629692135491898213139677053594758933263520532038926854541458204)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [115655168576413034783484943278160131093,1043089251941015599952066922063430355487057596139326061143933868181891900230656195914430854193,1897311298298356533896333585331492308375676283679226856570398756520792567541838967,28272734626134310309112014513711171612977438288389167257900038525243274364,3451289527230779914104258542435960455676127264230376283025574013613182,3451289534462001113269714782374789871211358975580289755048141772469375,3451289532051594046881229369061846732699615071796985264373952519517312,3451289533256797580075472075718318301955487023688637509711047145993345,28272963882770169345389227811053873438444063015260026161172141906198443138,3050351964467305641938741146755,305891440447448977056445572,425564321925098646422992006,84415795349599824209405889647301932168,10385792149422011077337120007402633,680645160898266666897266178268504032851082,28272963871258065882905756070343278678876242936334110792664959817163388043,80425190378338619327539685331330446476,10142413171556249846133802480874637,32209664899880449968965264942970002,80427868003040392827946692569474053268,35049241881443711800614141754651798,22798626846204369433636498041353367,84416120105873029470470410794578523288,204720584563778265943910902548042527897,71786750255154611560057517348058444954,680645826567266807663659079829286663763099,658865096222756314784053004264524372423837,10304662483202405746455433889068223,33507154756036302137985025908520128,85077488393296385530314181459028391106,80427868072389214134670140700502045892,85080409535702689151539771040641496261,658863766750985335018813778370789190317254,85080409446527484403136395643775136967,1897311298298356533896333413617145672422843480245910596831356035207454053126943945,28272141490852185098772248828443585271486267959527743818652701539413734603,2282725268429069905289760398753661572814359318945206003486878437295560904656762060,64313878076585832659271976183298120871436184728781,15542774155660136725678764730888444450491799408366383355702903159457467454628932302030,309522645611285702908032207,307089591692840209402737891,104451569338651978291909527976237208986731996842239940232382428857587947590262034991046030689437529323,170160981350517068493349113437782455535,1267801731894731082500184093942,28272977265654314664870166516846954789653501022688970123052368457735517533,28272141497434605651109295586449442085758515241315456171503975065726137716,28272141490852185540142948546940906877548698119472398487597036201493411203,28272141490852185540193834747135349462604713324304200530822254184497067441,15543241082743152595409062907822794578738189843386243576542735061399895201992816899518,15543241081833557573464746332628871017815727483032032318174026414950017891329748415999]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 981711252548206837938001761751699891967556552594140401861658486676053269412347667246090714275006948413105110425576246501344191707591730565871053457295773167084804314235973165193138101223509858319634046512916254177930959862025462576715614845669032290758296876498182501618830492141746308864729147992040961952575304964480903204144919088171761791027977848290821985723140188278915045446244080873214171558159476747998145555402475858202787347571058866805847501343542330534153783053382853825402034968458856509928018857671435549229106258375000392204182010273267483915013874447277027785140671034599285346827797886059231836708602980610906956508275513104199357341673766359544424473959912530567167056402456798138904370927303753018968177302349662777767416516693723395630232228685176400425867401377271909415549148044455984169017087205679636123679685685669412766334779845936987480675514514498993841743444419706375532404460732593208736164014653245542004027173345707948688669534139922442843582645431968858245514455830574666190704168179142788249963567760891047221448980021891266461421425214743122787464389035554951289786034216826140689949695743826244155373900686985942039381533209174231735495585481732485235517637850121454971150575483063879558097600557776203343118408948183233064051000456363260302567140960141008758042987952142813417419486895347919363304200773698761821996118367810143371582395407532298580536279260513968527917141915079398676025478166650099006930543351074625399073140215467749675449828865569771113410096484193964262037653131521383220810752249876995057299686894967648925489308373555442599855062438808867879372484619902377416761975871869225015671537627791011282048225172985586610142655978109759461361217751483016400618500801964949206013210668444194567317424522967257865994964252198253030159555423963602386758599336899814102329744382090134224516361518404584599208392093758332592904128821299089253855429771763949933951883906171546118854503567738269713852370786791248748826796220382544170606269021124204854513317970392589650412871391861320005879993660150977766354731474108501180766650916625404988063824294011698388545982502258180060503536120999243811300962734054296353538900427405711223300294603161298998321728684256873576441882878785978787487280408500679998983216526977023736183645554141792598905170029997395604247623696044368686685319243401199191215126694305416544569814812365830082718867803918945572856581676508200131888102558968361115368680091382290640999033243047800974671902615488944044147403913097403229207397566414902923961146617837063685051897667548506262616723093144696535394492496784928040310397038892450340587026840078163370598395674878072216421945219311438998672109142440481645023140876072631612233931111757359803891061958550626358212239758967092600148820790435810803474182465282364682935491744192730745883754977089746719243581351185329506502212646072689705411395943639171584344377951896433003327328080114507119533036496900164591950790475210223116067692287982019020026506660221167138563892079391374342236962636388221355386643204881911490392398594179833035959100538820691082361340507460733)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1897311298298356533896333511753741201393666204008322189838931963332413226379064855,28640030157253531367405363609253400,309522350535431527503640091,309522350427358332196894242,170161630516290346602280474172166977065,85080409486188720408187519901994628782,1383075031711492866864643115586223252223701,421287737650456808740377438396673996756961521560665078094468396778,231605383093061100329142283363466333143825160326227607776664517740426923554539,85080003412094492335266466834833782508,3723878398533872721526152509166,70455412472758985807693058785398699760,147561671156641343425593460808686712563,15543218858798681020868700699835923953565329524206190353047033128013498060991166854900,27451853933117726177014,2416730996874286876269943764728,2080014525801965721247528984259043729520377,309522350157131355680290555,231605383093061101534443968117190264072278158591211092301228634885961848207100,15543241092689065979911287578958342262404385912250589666435962516986152330435700373245,308310177638429583765124863,37783526007417282213633,4129919095638926508367939778306,127326405883167840388098224708235167332614713213558579977419534733995813376055194608908036,1897366486871432334331047258127973148934797816800025210612335699434503762655229702,309522350535479910310229767,231612229760240145734199544356575632571152237549643765123993829391729513379630,1897367392932787120555048385889879467721805743510189080848441066405147880700426032,302263925118853128750184241,1897368297558484213032888537624662542163420778213402656913818403742950557498652466,4558181610442864436,1897366487313171040720430554818966230110257727176604187408018694315374415107241783,224881454142428017280333624,37192959791947214534458,5709344705696373502536050590558954097384666940,2270405163032733440902602420714473203742527,305893801810869588326659904,14006555826428095419675884380261923514299496257,10385831787681637027841510403782466,658865095005395744771243453998926665135941,3451189146832542174206920317327236010620603981341801452795702444734287,3109856503562993133419740084050,1897349297326591787573337200196692061418454930077952668387256565804496421949192019,170160981320802880477821166983538063191,231605383093061104146110620871323768647358313082420204915589930179156037777241,425574947808184233476798299,23319422840687685449565,379619974628471217819826014,2047347418577496177410013833326671870900064,127328348626168814799688745845905075620395719844547234357460732402321347859217856525514611,1531978380609416704713927918124528618790308394895354109650957269129538529187924282634666194811,10385831803403870842890248682518399,197400175179536548943342957997673559936,25385314061759374735233,270825064560115206143391619,1219710258334838891068355997659837873010566,3451268139488012593540811674001611750328472660549628351014588954621843,22717170333585490824870647099406229,4995971333752116876911113419877538653989451670,3451189146832542174206920317310902457008398935095559471638977570584472,1897366486208743358691307331754621803967596064714412480551748842946627198790842266,127330230949832814331882135995319423447152732632506929374915615162211323522111479772788717,93547390251304016916283740334963351107652654348273,1388501612956475056326390425443252447197176,167496682965135438651362536296717006841,3179170265135431970977391196154,213351479115628419907358341865291986942,114325940580628117139855841324881065983]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 133336207992495120816691671435192350604233970663725450901061962684353347609389923260637148185354426260531409560793325870468992666298879111817519305847349053548580455076618933766629983255815853022468324086285525376115300876674552673061078074265386489667737636280587241206264020753541890809706838860299666270933573202011531360671104024262217684845639025954152431044172587801353582165440740093526182744249098413524754820689741966178950356910038926545157110625540214163635888832525463522747413395950484406044302216044231917130847646822669243515439281978042909214736940450240917214734414413985136119544211022205144394434830055219364191512087146600576916590492986257247697892086106521533271449206935014692100801698281051099482039436204786323181819821722002363551493019115080578373465670009998743462744222416898963547392860396071587645731104649738111815424597942598173445111414171185950964055484196749083107281482547789366307440776649904942944276826300839475667886263754624554506547051598949693194713989734515758537819779725083562393375419508395857521945268334243349943506500129012843377979384342563647101094388707696699502540109497088358160869638817361977235194689164677786917609246695335712283077507597029764393098791268523929954779233841603125107675855781877024376814827712758208834360686561695022789259007538584317622112224150750884033652531428437687454161994602664169346717289261286724394808882679451998429599969598836916861014977089826288213445471037154262774255073267937204450418636428071091649396805748313111005679547362138423541335927697798365295585410813405305065974230553560760071724056890885960589995362630038427838430404423146602640519160794952446614117977725624641463863083345059099459431680811916434895652904522411616241147091020902316319934229975056953811661067919423676074939672660302614984300339524638144023181319496807362810875522909674099281885220952497901373040626975630416887880734649227461198786655874584411396195358435664441276202440021591100980003316258031623415700061195211777615192881778482566441452606553380221531626039120392000945691233783470483035216502107763955051361688146863921786936652791295292432476885083061309870132048812987496827663267336416334494852468067953097199089210775321975488105890862733015013122242218905710463785305911550745202899009738566951450412210733212824628359155413401582241057387248091486766338116364977537744226245100142497011460433114381543573186868195720734091308087763898114718969960193472545582967132755809291146241999119648344652232807831919281228492827616024907540540143737902778841224198467081936692880860745232041069283921139599890088910728296929179713891538385068868280998916375691694928971836826389340195325100124897796609070427922479741304068595620360318291899808673916536940955165914653314982475792885986331735792843050608533149857605032656527418877203193047029920460226381087652514311131047428487951921733977594346923724978571711415632840002519151343047301098174576657207520591916317334279740701979536621239832393986292953071412335202183187033665528187124509316584903233559928057642944388584713326020526250103920931569029177908325128540674250488)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309518217960358054099696011,631607277945756658586032111525663819479441,309522350283232149005580690,309522645737428285191502254,421287737650456808374868202794078023302994208766422768209118542261,33832327020622881016240913838127542,167496845531464923659372865365417572791,10142403245058375834828819445627321,24988928965839043920723135146277307,284086703297816961370299378606359153028301531000882750232651130345188550195650,167497819087125898939589250229447080388,24989166711981803550128397188643269,3451289532051594046881228610814711303598264062692258458664858985347545,51426725787409277652427133629346372727945494989388495202793964,25962682755250377431154673724078573,46773449806549502104435078530350984275945426696686,421287737650456803624987881468643539141018502438502954327337777647,10385831793729217767115830553131511,3486193911581033170746695662073,2990958649203804257904779115003,213353425959544441649610238387745667583]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 108200992409011346260022586157763652981163478007004829496573092781984856624451706386980829279256552354331275929288885225640300311870206667834067266614762639572057586923058809150169623542131677052539870343321760314481866866496845610824937135730396046216895536487619391998570141281305377720706643589583831988342983414118304418322549418694370406076660642465743597290221822490608089025532498523033000926977251493569805140302353381529682870241763023203448272456196901924066792563062615983934203044617903807296279990256399389280422934697624877768739479000837292935600613935662063358436778243745063790707849621895231130719667305611335302794911447671639212249241673965169300561101107514918189822911161106159979986200960119709735933505993738541869491051648908907462121877965321951288306090848801657174033300834049774501538220549069977003405439803384939824859382662620292722675236142995657254487111395484543688966756022162426959274686434545119830130257633035745107234663762137828843179364282203093060834130479068785205422740942609891767947317586746433277455976434515933764555877071111570300435608771384063557039276980011160496105118985941736660866279682505734982586494849408782252273687575570487641904935388547084923556758037734241576326494545344852185836079102760610079184837681370522539847594512657100480988433496576980777011160074949259264042241113251422776726044637644887117421953256510074463637562393396365738566432005643753035223443792753882337382804073421592003964861339019994397463031521730704675842930333156961128783967416388328554381293918111262812826052298827307268408386707485108990575273616920710355230040877158763238819727684763341105109983218620724846099169241391273185435619080664706945169051729996558217049573246205352849429653266061563731983638708428689606238339648162438915771264074629439796049574803202482506149191973142453120954315060126119588651914903223483820050581386683373686349151475695766194284269765667616542383218277014789121898207854256078823275122208838225330124867425495795760207363526519124958320102198433026295580654916002493905538843285940964809767130057803318596855932492374436812016275836268671260804097751620898268202540836823250656735805910357063927466487976420064257866851113486699755172965518455493824517998191781527930053249623861543167227999142615966836828611387406336641484957353950156351367734943404714801488865104197799683024013395999633836475978809548558252670878391711056164479990928673177369695027050516970750023609824092648237562485277461653388314257304717249351565522449768827654736756424633910382599934561759357423113296442273951034511127513426477157537171875923674264471140232057931526581029764119262115965359567903984659035652726262548835152800335723640156705205376283511799815741342408024668947122151202704619168416457555398320121637483635238676079070396894694116566064452973541549082849983364588318851280013666738454414590023296819062114023908052925)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3050406367900273920504092867141,3451289533457664835607845101913928134396781339899186078224802716236473,3050406367162404157555710802778,24989077562166415892116873770613598,3109852876785516261938224773984,3050430545531222493149334387554,304677644146900954252753763,30107896884559181429604,290170534095339431124188005,34535439787401395223398,27451890063096927402855,232141652194122239212698472,28272802026000978185723472706357231844706518903357152853119384836243372905,3451289527230779914104257784188825026574776255125649477316480479443818,28272963785682387332005442447872941819969481369371728269429227021122059115,3451289534462001113269714024127654442110007966475562949339048238300012,3451289533256797580075471317471182872854136014583910704001953611823981,43401632217765897637516059833778577677148866220230046212919800652600851313,45168479282544281967099357334521496192976350117105665171041406853893471090,43843343983960493719911884208964307306105737194448950952450202202924006259,33647816052534278273911,92085308663880998286773047975804362804156909403001,8544926024905223289047293383725968802223624469852835394811982144920573773604832809683768008686458,27449926251735428283259,231612119332311762528345905745959605710473198454966609057380371747555320445820,5351970701167052456043931177852088294202360497369256708062768823712637,34977837320018503056257,35418919665189675907973,270825063190952745406741382,23071475820448961787073899903928061637347937691151588667498145621446534886807376411547,10080411174664001026121109800161048813334439056196643844621726597070688879387861408683856998808490,1043088754192768484278787136290054911265029036975984720623062132313331779232927023793829755819,25962752094399687247816815367076780,1897367390834440525228302535974397806067173199700499556125539192691789038263122861,3451189146832542126314972093178775200921939858101204113405772297059247,1897311298298356533896333413617148595738344912372553070043478762474052984311528368,878084388700538095380216628507063606897470090204773348405964812956040098063112483845937912601643963890609,45058051340995632946500401240725265248850383691801019174873821071620881330,43843343983960493719911884208964508769218988512699031141165216808232205235,45058051340995632946500401240725287029580647141986171003383093981367679924,43732916042411844699312928115168098142710034219329456784791889330398215093,44726767516349685884703532959335989807862993911321992448735292818625313718,43401632217765897637516059833778800920992380988665278230144088167655848887,3451189146832542126314971780902970988417104991687290453947754044373945,4327492727815328143846584604583491172326624437275832031925718395829179,3451189146832542126314971780902970988417104991687290453945555021118397,1897311298298356533896333413629122678340770229660589794040302710939741852048735166,3451189146832542126314972093156959910811669481220180012994488033000384,43732916042411844699312928115257382781966729310895671363654992814670789569,2942277008724822954422420729363146799954090843888041366111726361522236701796350914,3451189146832542126314971959352488719627960343776034301843713230289859,231605383093061100329142262404436147754966432598662342516351168676575647677380,421287737650456802528683078712873376768225723846458540609036532678,231605383093061100329142262405533210630600489450828911598294715655059084032968,45058051340995632946500401240725281592374341680171938957177271794669632457,3451189146832542126314972093156959910811709096510658220760685880458186,15542774155660136725678763324596955424135309384859131906639640549298852015534022507467,1897311298298356533896333413629113543821716106772555077114637682553822110976228300,28272141490852185098772250291015821707454778124468753431816395397865978829,15542774155660136766125271570829488199782069484068334869518516475110098943949124058062,28272141490852185098772251387141815589369520918615312144471538733125909455,3451189146832542126314971780902970988417104991687290453947754044373969,231605383093061100329142262398590141205642820925847603186223906360898957392850,703364613554146319849416778102681005107034977006305391140216184308651392979197430576590529083807351225300,1897366486871472780832463611605892196723976840690809750283967146704876324151802838,28272977344640542137904188577006319548260272924240385025750608529675172826,231610683769058464647984730738614200363475095735585486009123032036445357259746,19269063531213303847430681785424591628792675300,249913362270612562563849539568848878565,35340392484714519133801245915583399593266043636512318495658059874876439531,25962445012733952538744327611399148,25475320552990240487950333286202349,209391782613919147288080060186998335365298560172167496797611431756999852044191494719716334,23041896886558697577210145881340911,1164670196562020062773915070718218779667706778281294266241560957360453932515599574559367017324560615823387143420512187427153609263471765961980917,3853582741989551587148462944834412143361101116389762402973028174857081572145690812773844199126704934229805634767504686079]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2436194828948920683600414171760653166888258404597112341608245978279519096871707277222681495059220860330112935508190363616183323263287914535841155554893099511154936712163619482752640252425585299344472218164235837811807649017923902751406766031290580150776128619593250087732959707540142997569760507281617835217460378983772598054624204968892331527059936599196038178676987680543937567760943828467644696063277874201864409184042268119328742229935394854445754150572646258907519441855528478267392611821005395638858628909855853926527600786431037299220501977126212623256034372895865644655561506158869038930136452611750445983662577871249309750478112981933387491541446267321550876182978791321410915357824557150554133555463133217084666639411966666985634247098423116775391811970713874026647770644385516673303544987844069912423503126934211443800952150164463723147284720791747356971028719260148517637719809302842306936997508161882360239133556911848055179844008371711481025202098426555069125926654610540212320518989437273010987822908535185391924842958311830122602707372858023397505881509240963270023835729832841803390005798335613208731433070299685820027721475127757302182425450599890297901222856188477655580265305937508461853384154023977876358687472847387598960436523719470378766992273768666744066317286734292012419865779571146128818708601964504346635571585599975208568943656181347449115699552320942824667333054148350083563751397893998563951029507335839030208680098968600809697569494022141761720641757928145039163030216219543163486653244719658673762301537353336762773613755045373761523315262548991110885795325361948594245030755348825774434045366310889179490726805987764586304085461945648110579484910240563316636077357588268008740421499315034744430667650915962645435983734262655620670952374207457448206351217940591621654259344028436923997970768624212550390496801530174996550242831798271783433958118246653192212693787291190752108961167419802818293052392825629275208556998465486383262644643932167075752004657999327255229477480771855218436859634528181778980812248119251376145300702257156993363090904494442031463937608467711524933904284570730706756858842670043349390816380984503493911169918363038856202002371897449515139400332822884687466946970242326796578018625074864214198001840794390923860840310571340378730639441637342533926905077178926055918415438841926898623342943781485208233089686105088169447860621439078392826574309478478655164606442408418111615840776673135175695878608728149824657475267183451971492542675979710574733420238950224900319049826184428745625710779700293603818912492834189402122765167671262590496123721706092903166559514150800361364289213635413235457602364512654189027661504462946647280356709495095719124752785787000020461163398057607901504924985637367223554504241115057922984928324401049392638484901412482442901997205629385426321476217111110911192768139228926331690998239631883060283173054859335865485886392143871288685990962142116528047146337945890933660814926883336290631817519641506564367366790156291501042727055433092685729567837374724128077722342489715189103606536460839215159328463376275106724398963567559253894087678178296796413305934265114965849)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [231605383093061100329142280370311782716963130866384527244968099207687533542430,85859938357287372146407132901880070832950207032277700581791788526426521321963365623204880986651147304,1307904423212623235224398892399497422809175885040564357427616281968770841370176383543187258426,2535609513880922431508352711754,1393966072005812067283360551366619857075385,5709649634589860342822431231441115621954075850,3109834742898240070094595472602,28272141490852185098772248827016250462506205543131636915082077764368252143,85080409288071160260159539982821145843,696978714510857997584610032800088267341046,3451222058932410217454051795589542582069750784359841014476077584530691,2899434475798593656230554629411527792432004356,25962742157029450015573802086087942,274490611761449387114373332245171977482,35340392484714519133801245915583399593268639814654564703960680978969443596,37783526058001260559630,3783298311641217184498307546383,70000367845858703310973129681140929084391242727434589432618650750936417803537435890626958781490052372,696941492394537228280817030319347992542486,3451189146832542126314972093156959910811709096510658220760685612023180,231612230582595860207532823133256574215501287919333741186700399498764821118419,760329426332696460203852273346751435887362902657744349,2379064286674516979882171458301847846831774554028389595141893549533770452912881118,231612230582595865832061183318052418477075185543303792412371185832498564087274,760349155534353765500423363340960759360862447341813229,573444107652835455147184208651484293753528341548124193675806813843993067729268823737597187443046902316543]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 16116198670731685190708268281097511488159221368345339895872749864638013130515532081104895715836478647295973651029868841291149471134109699513330755771981437189596507765524702729339311247878705612265197207123358018099827244799689510938084219746494921693283584939514375959502416250878281062012618873371968908709720443649818064774857362222116800363992862982589072289302370930807052114853517625590854881140227319218587631093971654496333877346859696512904053666763533873740032690556803030467046786489765299477711454210307142939954208526057215612662571864531239110730825341779470086772037146436361351193422717909932512054808981990887894148047668138870889225971035609257659233806349772803757368655956185197912478104212688726837735639913885385129402619098353935239791559420869970219799710339176057972866364725576006016346404454318182051826749215343736361273740699250384898596793705992742791260332528439515334654842567824085257874071997149034065211618784858366730493175254230275983141198516065863286245711693993957570263326938689889749486618659276023200624542272343331197236418078960498604973981507337855650139786220410261025003390865487446389335377366496629573252216544767239559704274589943697775843218084981995436240989328648774688407545808626043408553876674675433353492805895656205883563853433270744798502219483147704082159158557010422216344811929076647009690491398658240209862870979974491139692104536396109454742816036295434626389357464390817639445589346473430218375362061670755498265950249106919397123907241062597984083249232689651074953691399500039316623175611231253982572106305488943528133942402551677145821922884044416384965124422050182442313252391940537225298637364311667461393262470073987093309240722984779649956342618079880045809670277980372886191791895514943503935441918778058866365797360978942457803411367478673152388178634306714858070405078495764387304984014709116907604841064286814041461825586505564195824483592451616695868446566921229928857994824584071342011670257550326559929534481550960478873196097852008762619969771574937138225807236880812712107817169977380073578592547839055688232112414144904066906406767008395953814871446967527237108074128147243179899859815607366238539276241506320976486236353099764272149755768888344772992119142041695868505730566048446214130989154940732070457183758151533803516177506321332882688337394233965902620623289967524674633390607477581796396000818747370205553919123251440812098526503187051558314738014645866085812398565916348233891708784592589339619184006220708911013112676603101621170805024903701799514860394387452055184225545111322166148938696434641667961376604710198266467538286723077576123441190396738838775696945601891776436410166440523720119353716324737395311361486141977276250273086053908347100097468321063305717082635847310627650732302143674686556681945011206044753207686056471008010706616872436375071426833713947416410408241537736184098994557380)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28272977366039533716739846573482423948240280255859495349643180361577840174,25962752021863400093065534578933295,309522350427393520863952439,15543233682899980380990002823422784899784445795181543197758332462905576665271377903164,15543233682905391484928915791212265449253454955224476103320416573952932320339152387648,127330170330363686333178018324501263542156322254823400639921689455487781813130658411626052,28272977265654314664819280316875579583500836992204349585638486300251045446,33059411797997385596487,3070215825937757376390993591882,309520579431856258723266124,127328955902895575805043249454738916823478274778814584339314276223125367759543860905033296,28272653782499025023124836085508741994307684157107199782701303956574748241,28272653782499025023124836085508741985003088186612788672374654534612336210,28272653782499025023124836085820974208481665810612651176752774301524868691,28272653782499025023124836085508741987661544178182620418182268655173025364,28272653782499025023124836085508741991649228165537368036893689836014059093,28272653782499025023124836085508741996966140148677031528508918077135437398,28272653782499025023124836085508741977023176922434260815400025837819149911,34683500108955326234200,34683752310534458981977,34093276356190658510426,30256281531265033846363,34093528557769791258204,32322316867520503627357,37189807122656219545182,37783489987423336545887,231612119925468436814961772189533133014274582974479128800976660254372777606752,3109780340793401336040654814817,3783298309870041452676489395810,231612230582609029466785241901642089345047115104046681042554861736297564651107,3109856504005751019985788288612,3451189146832542126314971780902970988417095088166976170905554851380837,231612230582620542776039766787603361731013282239065482208702967697444539645542,1897311298298356538833651314795527622479845204050704456585965299354531372710411879,77100497796108037216498384104569224808,231605383093061100329142280371774399391553960396874927278204624263822791589481,127326405883167842044598239302128725700765511451537736395227256454387080544013916920790638,127329016418607754620557494574432749898048922040013217084657582644370750929255463539097209,80426163963710155550623246373941460655,1043078806999265231151234896489685421502713100620204053528073196936047155264393507430560874183,231605383160464262827192950126334940785314693699597944545528342715716672077700,421287737650456802528683078712873376768225723846458534011966766981,1897350200737190626831248861485280832579085400319828517535296859658176651825430407,15543055790971945371862215528465576744461138182720692553734825343963650011059297632136,231605383093061101534517539877965581411213213672898556190557054589080045535115,15543137317647589716085961092085718881223587996560308743839476787841186047446880272338,231605383093061101534517539877965581411213213672898550145780346521353337094102,15543137317647589716085962498230076374729470844545728189060642411239104233665752645604,8544987151900070997506098899242954488757061999688188824786999906957862565326830481990170285359103]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1885414444953583094084444467979008057468052681730770211906706892074837139319863350541107854394887983311694476858171848332327945329797709350730517194103673864248305596608015540911907283451486485619992114108553323596173254146769911313509189464357167075490972861066125011478011240034130754429697964972557474303692008481349922516212386367781275951934090717921560640389439370247601173858147767351802575245531972233737990495778706043785833735779734592999578210161711505393406733113393157921911089296885186843798073101261598471016009690412741363603754269973030456641301532900327199457906868274797749270575720313036540272257856922416254957232958941366875268444981564245256166234937588164905127888365871511363628224589970053648004064327912572623533909240460824129708921107088751568234162373531564524548172660367494693511726842280334477152859218423347886608170516047108354697206377709302993892580516026035997042868052184676890362264526982598064195485255068946294062973926858394410727063352058371525362834491970712638293380853088846060610521197792000617552125726753863780469010965828644337808854824765940772694233292247990107105321159563310562625046476144018626475114019533768944529966355691074589840654725182880648160304814135522199181534630990700039942226086970799030788495300531104154312109924983717034493441260831718050745901810211238268286364964808256182524470259011537581829410412545821199473232341019906929131888457935036029592367428909764405498589340340516890124848378548705531749591691228533083259448255985808695775731598842958589187960983265652396823041094880673652177612713885885255001757234827615007011040742975470355529527363776226541057516620531489461512276592339835693687322933725746492138334082350949687418292037248112575010751669852877083992506980387723465852556095519617313852041238249441993915410742618186586668802753091014458589404365650259374247794576022003824323382675852455137607708517591373467442017493242457695799448442943961500101028560131064355388681218186800098168493600399732196688099171663037968519392837009790330026865321382624522058237466245886164627441830775428490909855688654672229900268066466957762081839939184730216249523808201134268175487878708435646545084435801024102226814245215469841509413666999060757789955852842222187342933875713872759546170668263909648444666245635570622600262850684618169563419871177778507718499196655146832292160108843500844217302566709148435129415710504455354961130482365251678253222225959851368689042615233666284058564456381023380644989226214400558153939449739096501262883657891584805267536222260762612578474978398318359492751775336163785659980357884116079946060607708288451984107157873345936877807338799048385618621921893016842778820373105413888073837730454721093255324728273170523889391580163813623226856559875580425579923971061588985691015319489896158900680382304047541956780979503256055327645674157588574726877233594792367833592355393872643043545436601662364645249743277925955240361456110884428008628411505328325716631050086063245670829343382894412)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28272141490852185245912785629634470387110987997179998797092327454608900607]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 33553008612106684944327700940556713954690527025855544728918167296886435125867687081583255189650928048354705412671092316050820175355034343662515082221407047691873628696702473525060340705478751163762216919885767708342718146687039924658044934310501469218201719071129112167916224526632679617657915555001136381108306384073447434680936123375470173825934680762405711131909929718698364406418031143030849224864528818719758444235357121094031650944960862689764067545027680760416649800755033845021084164487208765264434348757099788186664414105206545730725153314814997392465421311645352939693527713009305377418157075982805780409055370599597213458705751414231421580124576807113244285601952349729056933413261713367027135898690766288334987142963992297536903712967579423371454725958900491392377966397789058692724146530751094711592452746557452692270212463217921222598228910587588105591626344015735796940123315474404652842888139957544568481683736740389828551029263985890021427199610961979246446764785753046431956715324713293334216415288889856220889595065481882449021862623770700293042903753389356733839523372153791486021085283046613691117536857598357225967821447395107606039525094238103673714598760940447261791893514167652207123226469815853357863887526895235467079402615907034755948077546463544462710947377910739384369932300694306556575178813214613547101399364243115373149896021634483130100212734664109998041070222563963273603449930468411900908794150701422076127280781913957468852499854473669719516665296583580771557222579287815343877582843348383291735203091429779377581388647667338656734572595787816151940759502609870903891218844008312875552385804681937402858938853900371702392851660562865057934421372320380818472160143380961952473496816771506170852199799916680594792381210845874373163900774617114146182962796408456228617422899632422573376260094589802972415957058827251760735099981929113250213200486080652683457850616487893317559594867712951095744124368408467105093783087918069209873721995846587157090543701873739281415095915579687925970404804109252027015334425133363628222129742733500349992175321194893668440952521512992712761752412023341242759165706753582880154587215603617982105251797148194407071602708653862081497307711229961183445422374102885897738223116549986853249554233568961842238686283297879307206633737041581929377304229527894193876399675744313177858476410677638782739537648008661282601735523036705638238991433091570780277337619603914142751121523221672735694453006373138242420776949793886003595941487604781958986692615965846799122318088956691052748324563059859034804345219973836358794883982725191152308558904055467826143164731263304042147778571216129612218841523140602726799329767116466730043135979304504769310827066058740035923355754270434137370255768762652843986145913000075160660081329104201711747021319058513657688)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [162183666115914677894766642090092577285,957924453586888219990973833635274847356819577972081170,658829867299431735663397228025385166094867,1897349297326591787573337298282395910545123905170961106453933644467580689514938909,3451189146832542135295900725029276716365698995103482337469554129420836,309522645683327904588481061,3451251682433963015518168467469328854617087026664338478442385966547496,36454819997761696743979,8544954555843065766761435164754972576322402429389366024319198246266735729884053521616133440848431,289508495234781340744099806540459209468035429470308913116430826494988473254449,159656301661697172268643826926700147493987863922034133280046696234942221137422107334722121,421287737650456803624987881468647433393380218204601167750116590157,28272977366032101383079867125020946150079548712187475656259039032614240850,28272586346427640980551238573877838576836944197843330167364163658224255574,231605383093061100931842201511298874720955913993429556046329166765588977992336,69998431895734767532266217312742839426737164180455244231963844055250848630323989167634505643934008059,2230850412450752249740603297408874790161697155801857472875591865715982188193694491,20771683313496754433417803426382628,20771713024061091267226200766694185,3451279651591916459666623524297338353610150663591766147161884740993910,28272707708975181022711379083296563744179990034735791491425573483467162488,28272963866321753029157813009954370408998629197901324595338791166346707835,77100497796108037511700332479450497916,9817646992406181995432670258971518,80423567785570327193959850130151359365,8544987157869346379670601241847518026766507034590861420407327850256874938584149495911674186482644,8544987157869164358219808667656929221923931987893526284515645613858949816726511904214363977728990,670534765735172893870089415170500831530915245669237732,573444381059200503424301730331364235826496269756661191262631858625240762861428303150708191772439376479231]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 508675337918744671495563448326536570074661977293766570813146108910658757068158972891893542548840973933063529722109441230565417099806873886496549296197926481448242702793251660642602212847786997433432426468486789370464130505519939480856676903166671339237414358353985156573286858210207920705432413412344224817443611004147939877660236327916761068798885767063198196805966294127885426883242291474111015159151442018427871364760724107160523172884622874553325355092462185758743645167766426386292403673235022716564595971895216283412136895631358137346419959411135756037954715734930082408288722770727838022044873798428274908609101803208527034960928098430775029669443259645515751435420487000174712391036680059864474506220760263636827800464425036231268664385110856460525355535708734401961458452625653589437201864348914301569852606830327489859423397091554186853436478301033107413239393254063277024466962951157350966164868834584489379954149392100344195880521475353166579873502015287852006565694408464745619916652998221785898856801967335318221642255509505705520988780874281903541323161988211988987833262423403942275719424000620879139053359057437391468138004694784894279678028561626824406684050674357897679748483294090148825314173537374209451704492646569873930392705373126901330960769978040930691272600114636677849148018550738264615762396636294617135957867168378077332579140286669569276499006446782244981631919764822912937112139501631495474795645569357866111593808576509654051945092577353512033455351577552777492542011520812128751177926392484869123778520757609885304746894755789650661196638894430328306696955526713248280619014613565476914946580897481170202172844220266365990880716500938414547666258009460082564510058179587874524906166244513796191469287271628282122382799820159737229972408883144243129822131877258313282624084646218902055709391096499102225191244053471329863729386043781815297582611045676192737605786182340177220099186463623648333623125631561818634494400539291664363345926946246692441097477967738141572388116308007760947229094629474864603426453973465999762039773008776997237143687834535802487877684110187510982261838183544098495984054812781151421521632228835294269829071185700559237882774646394745051326159059659457132591048583229319653230505951070702201820841728888028582188435994245271396025916023925866704491463519245957168698508757262945989290729298378173425235953980133815086276514506999017753791290459141838310407221814850321015914593273480367177314093083626756195328541387232707859738475191779251794157374648779315722965857566262163287804789026871609859973111587561646354825543143296907600281814813412654926357181230067840321983054755562840355572264438036232007502710421685559428759067370898713122001778876819129033085773654421506088702641092042822939136101386953831129579003172030071028270467142659906824948458242898832777895027137784742020722046334084622305987012577367104666457831320859755806836691433877170)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [28272788598685799166286329233421203489927949384505653391605962990825686086,2371653596497157675960997795933280203049871977543328952385582849775904011557192784,421298785594716364705398379430827435743426594233989389442165425402,3451258265255759402186447642003975064399425878656654108957055529174267,3451189146832542126314972093156959910811709096510658220776081459168581,85080733578840224238141601108251297108,309522645683385090199995739,421287737650456803624987881468643539141018502438502947727046624604,28272963785681985474888739351138041518147297290587177888086970016935462276,231612119898528242028385025098112706862195656617290564392564295591946317907372,421299990798249558947971209632526447712332381271063164965134026211,231612119898524951019147783042759125815161874154108574186143529302444932515301,3451289529842054236025116981944513426629165484224229342213518836811239,231605383093061100931842201513491305887840753177610850644764400706659004892649,1897366486981738936367814139983298626417586433626937421088255844541425762683504108,2535607094258197599580035007981,25232407009138767390326226687411695,28272802100058124957989961848968429598892844192501323686375802298455475697,309522645683349901532939762,1687960061405104514191519763708497760667123,3050435380791761079498494494196,231610683769058464647911158968704185520875495060973092600009640821899207296508,28272977344640542137904189307935712961339308900448387551362238612734133759]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1013547343753498831923932040435678964961895595100974617226537004791029230873642447655258847172230943832373134157467744731872856553777145722728876829029456130481308286201660257830762651345723163749000739692707222105242578972883179331805545016858150474322401276104690521609691843841401429643341148740173168928629387786236254386626213506461807334466334003689747500924145243520476597551273441057604558608243735251075614775639169996670427821978029956757347891777206098166369403133234007923128844086444439596755808601101516019981545348237273861853070693289567150804388806925276460069763755697741370819330766880615124943193681249757182703112315368663184918183085965747105265730821017106261939516079864717286243393185042577533325275689651952505159902238641463002797779272014620116405486345851887745249859221302969300630463100192242858158343744452557861949225531567812792781491739147530117714028160531246658293609255095588986265570559329749381296291139713148689327847342543120271597194350587390989755838828340512777198643562520552746629629496441458631573726992335908965000808648817375588271963207107432770406575449858550836606613273279374477561697180356839506218802799348450525703669937376535238278331469497823052635495023163855058274909487672321466042866864033239069419518991067229715963958760570125859378538280363480717993740842791350338558473336385019491132238115119448555572674081545034863786121832920883405763315200817844279126666033057225900454041038514388071592848310521655669469984824981045631656267220186104770340887712464010328066433541611636378234543406850593239689730230658755768791087895961942547357750679388884228441948266419979100059929394965548308805685062609129701727283854015759900705755618215398743779611718160372420395577985109044827034045828392641657357512542836577945157984849036302483136532911440844667866827184143154974616895462508465932085910053144235099948379244812106848035586980556602908798304282460342663897179806260293396890306787908686445309065422785116283906588615082918128190703681373512899104290037808036741860580939981944093594614210927466424131843526966429297398569350063320580864435239589637345057945971039705477893058578340176624859832722554256826013492391754823447623417991296340935203757872019398612761505042720207191825123564562032544855224548785830983448355013001562963272343796120072773421019440677483094783724143018605526194219199563910519872404132398511273970992891878594027069266855050164118445152477268490072224721462717641286346933356026973763810990228582673633840558880754781734228684801180539566647431643144537490387340154096025202463861344564015023388443033179871567172933098832498467003701423790365756008997117497329638607417083532258324882694498060333902129931438617214845690880097621231367281117523891413634314409410802182599782280255435653902193615902461174561225463323230087297679965047592494325477633577850666006300374165571925751595837886346375195279187134635088148696401465071701608018104841629)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [421297379523927638088773453944130206445826583850614792160841483913,231612229760240145734199544356575587991477130598628243643103176724696802444976,24990186706874328769009290004022961,231607591786695102475334388199174412989552991954612882185839825140881369515698,25962128096456822802569696576849589,421287737650456802528683095062377724922690960563285366660890642133,51426725787409277652427136292345653766809860348788950875162400,3451189146832542132302745371737438696162077034573268577594201374377770,28272586374405838696196981076118392241471266654009402672088562241637369643,231612341010537414481081782274146214909479100960891139117413673653134397720364,231610242596533988924376578756698455168287814791059027494345579987372205852461,28272990822976205224073924064389284389451995139116013909412968772964108081,3451289524619260386901780149309687896760776150470489613926437112170290,28272963859738127224280652565495373514183535201355489086824882244447815475,28272586374405035227174851580980621260425096072708141570591670845219718965,28272586374403227176669778598483643778751876275306838876141557768524842806,28272141490852185613759605923099849968108617979274465852477882535362086712,1897368297558403333193891471037765686633715085466552098808481391487042297611077433,37486108081297681336123,231612120114214391557933390048876718130332919111141584415770972187109146675004,231612340633037269839101970191437853974513432622956427438704342442372154443581,231612341010537408856700547653064833625676843557084410501951596109539723626303,127330170330363684566263507604517836217906475477069954535298605546355660264951503626618688,15543233682899980380990002823422784899785337824989484422683993891636482599731617122113,28272963859735917684469796453866503316306566102777021057708430904299276099,1897366485214730077352826743932607116412540935875862055314356286820110558263428933,1897366485214810957191823810471614582104145256896432011021873574407941374851598150,1043089252123111163109618050848188469434691341443391570123504137305539520303077476900434528071,231612119615394493743409521527479047153220284146592773458651875463969261930312,1897311298298356538833651314792533005223567992987107554989643462225136003062876029,15543226269498135055247100639457841824322591243479017369674108276993159873900978292609,3451292815628375029314960764050804133869463130547877313963702042412951,3451292822056372411631444132365619980829950447692228026265311527225274,421287737650456803624987881468647433393380218204601167750116591549,11240523008590895470391432252665971434579085247,3451292827881522822070283881205232565566664881835213878727935555192816,3451292824265912222487555761235817857799049026160257142716651675764726,1897368291815570717354346453105473258032938999596067246324236455147276272694904827,1531978383159488323589800491125418469495112700834503960833165504690180755441551465593642600447]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 109159458041045322436164706565352512200608406147737072399465197248977831240585079457058773850670053381929687740810163310252174135321297754035262282796818745404755657270093308216444363369432177449558678761200525792821314934452076689311237614355622771198914988310708413421241409450362932824023324126321746723502872424842021597173367671799666419803767851625520713412048196254131604966414142423870659902746482876721164700030756994784714979422227237813741705310910386581382765619325538488175232159388491744103797570165030973496217326360454302100821064730885403220913670735253947437290872509110369269034384153046081454419632361129490469999345800213058526438647644126643610491790753933206217769828208326415226111113976884033801177891758786659305517310577120759531822477320735571843717734321669186508207987911263365310962458405120992042867014455071726826425086148197503939992990009235567643017353679827380949536033200079978364751729514047233372784543833081010079789454857157942036388462717597533018408271138859329992089762472393627206152022963912886528878433640089068133936635348568236342723542107547946366415748277602740949678246002272876766404487242112679983568405495850517518007491748025744486015845840164885950202590108713793797448962800902545139163510562968707603549636842425107091469805413742150681365272217885134089727484358351645473054996400277878581037827447954670758598418354327232281329818309927710617397603834837495849249390831212809691448711369703658391578579239587780521952556330344843944321571963787408983342247243647945249970780070493615952760698646298208836663434554046580849242644550186864039389980376023404785305314293612217281853164291944505993420586757437712053077510565336058542684478677137045449695347221322237283695028142463645558998307830651589918811084968948117972936650649693347634489855608483542814616909161008228442337823366608101227884127187283544668814707944019135082380860466645296878886847914338093690416126029395737283446779914619476741585737756478424580362189211149947579670767650535269216266870860229008024077446691589644955143451561897551830793193877102941250620265114088525036013990316667912630265144161345520592589989614831150804301040470960769246735191774175774400684850286055449981686366831652912123038463939355256121618153603555312396770893254505571184352398940077405718295775425818750929482700088299078913913154303627629205775536041520116317353464706457451345412123577327600465706686506334590231956287304015669297395354949821770357951798704955589299621260329961084460641484642664996973212511654842521675513715177401555643962530794051152049843293339183438637839876457565597634264419531934705014731237151974196618750116573791612896859480132094470125438623659019851243051614209326474389028222074905868092721025696175631166854351734552400833465544523740724384432096119336898261744968492962060178300302321911018043551590881291239175683425407504259650814057375952249743391437493867960706144768244626918585252146087262709907039538333970898680790331088050975249867270584200808003573584853656623788449698244705996245741309295488621661664447259534355749338490698420711310198549788821936574037086758844)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6277676487720859088431046585613570889641784056321837812170]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 459 s28 18432 (Replay.Compact.unpack 459 18432 90124363880588885120558545628547423635955443441251692275240517306937430468106819395030340729606326173750147700848730013064398058110297993031351208673669577662785025725692492098356080753444284603907875093203496319915895890437733424929034637044386814581079987404176194535919807605456146184588627810265612155879195596859689121462553773292961240494835839214719652818182944110598332160245280759389598527939002420212804067436397376867649272886305156883253079277320527965364186168989232862567546964345618365846956168586087587667388859259666813842296006200401638052715658712924657494828521338958832212643045809734162339270346821375748989854100446753017655554926538550959108353583222367587594002009216076186596869539998608763564098632041816882484335004445145041630532834134733973422392530394488802982640747741513689197038067585720987874712632366489418175009585784951039164339643148777683429855502906548374849106941410584392605281174657197725599048278536230447544651216346581242373325566569177254538960898150281514714770220806728416693632662328397151536021508071120452589740701392588941446171082079828089452377790104864805380894973484072091855460729380362601351419789144084996424420500129430598778782946939686822373210673695805092567321388884700131893253504871278261653484907319748320424883563683467171846627318781406938760564714129466973484055821722164756255215267121790844563909197177041688115358093762093606820773881512401157145066003281955716032828753599807999880586854897807649080610858053012442824770053650137946401856559124059013889511119391303425526021070936981399881238557627774160956365148952661327315721216179641436405283411901170610034040464471024286487700559567964599610369422728136754613706905155504315190088817097429457584726191166926122684515958537130580937906553405729330465538551969862604348845664982165699909188735599697861235657412044717015016998727910516701491585284036016140516598412342852015125567532777137021462873732662301556024463213100196386258462944291349908165410198723834132829930928203624433573006454244299906549305162280583114933112716716061452801811336815455797961393014971206284766965837053808433468002764251466799153372841942486385863894786279478653101610089621024304138960089225220075002423612052350087514205659670762069153355739211911400506016583417868356686115588267273694791808349367413790641184644857246272914933597378235275676625945634582753708195012806262471970518169513585853995966583457130259354549651631802166667153507044315342558656032440186549250908994040860295313435425715336614009849995278588783726670277302157505730004026178291384)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429855749221875970904504229551887515279188028701338387873792 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18890
  rw [show get s29 18890 = 115792089237316195429855749221875970904504229551887515279188028701338387873792 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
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
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429855749221875970904504229551887515279188028701338387873792 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=55 ∨ i=56 ∨ i=62 ∨ i=65 ∨ i=121 ∨ i=152 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429855749221875970904504229551887515279188028701338387873792 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429855749221875970904504229551887515279188028701338387873792 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429855749221875970904504229551887515279188028701338387873792 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=55 ∨ i.val=56 ∨ i.val=62 ∨ i.val=65 ∨ i.val=121 ∨ i.val=152 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
