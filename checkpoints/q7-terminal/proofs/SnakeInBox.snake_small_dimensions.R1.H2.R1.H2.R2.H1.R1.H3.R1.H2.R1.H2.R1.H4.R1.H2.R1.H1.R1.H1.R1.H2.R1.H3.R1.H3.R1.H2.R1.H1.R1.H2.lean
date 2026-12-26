import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 79791760605869319544422404)) (.fork (leaf 92918464454789) (.fork (leaf 92919001391241) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (leaf 95117487743109) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))))) (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 82814444134824463330082835))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117108257235077)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)))) (.fork (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (leaf 47830433718291) (.fork (leaf 30238650343447) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 118207768879251) (.fork (leaf 118208171548823) (leaf 7896026202252887867526)))) (.fork (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 48929945346057))) (.fork (leaf 48930482233365) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954912905)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 50029859676187))))) (.fork (.fork (.fork (leaf 50029725442067) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)))) (.fork (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 8043492070650799079562))) (.fork (leaf 8043618172539944263818) (.fork (leaf 51129505521677) (leaf 85835946946058649289785356)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 34636831121435) (leaf 86440483642843358226989070))) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (leaf 18144022437905) (.fork (leaf 53328528793617) (leaf 18143888220177)))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 21442960056323) (leaf 23641983311875))))) (.fork (.fork (.fork (leaf 23642117529603) (.fork (leaf 94019452690563) (leaf 1351717))) (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078370853)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 95119098552483) (.fork (leaf 125905424130211) (leaf 95119098552453)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 1368103) (leaf 30239724199971)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643))) (.fork (leaf 127004935774371) (.fork (leaf 127005338443943) (leaf 8486322024707295297670))))) (.fork (.fork (.fork (leaf 1384489) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 58827831877675)))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 90068884478223274941366282)) (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635)))) (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 1417261))) (.fork (leaf 59926403964941) (.fork (leaf 33538393350181) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026049810471)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (leaf 63225878470707) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (leaf 63225878437923) (.fork (leaf 133603213598883) (leaf 133603213598867)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126))) (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 31339638497305))) (.fork (leaf 66524279119897) (.fork (leaf 106115288604825) (leaf 1531963)))) (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178124557991190806554) (leaf 102816351084699)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 33539064504365)))) (.fork (.fork (leaf 33539064504349) (.fork (leaf 33539064438813) (leaf 33538661785629))) (.fork (leaf 1564735) (.fork (leaf 34638576148527) (leaf 34638576148511))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015911243935) (leaf 140200551866543)))) (.fork (.fork (leaf 140200551866527) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))))) (.fork (.fork (.fork (leaf 9445602263833815416992) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380))) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 70) (leaf 198))) (.fork (leaf 6912925767) (.fork (leaf 807167736395659413314345648134) (leaf 69521130762156212991049862)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 48933166964745)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973)))) (.fork (.fork (leaf 119311039013063) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 44535388921869))) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 114912724082885)))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 130305886871693) (.fork (leaf 52232104534087) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 123709085524113)))) (.fork (.fork (leaf 8855446076609906966672) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441649815) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909905995) (leaf 52232909840411)))) (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 121510733373595) (leaf 120410684874907))) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 51133398294557)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 51132995575837) (.fork (leaf 123709890978005) (leaf 123709890928845)))) (.fork (.fork (leaf 9298167940976811278492) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025195735)))) (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 140202699612319)))))) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 1843297)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 9445746397716005191840))) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))) (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 9003074085041039229124)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (.fork (leaf 56631493189671) (leaf 61029808136231))) (.fork (leaf 65427854647335) (.fork (leaf 128108608643271) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 128108474212521)) (.fork (leaf 9150666052579048063176) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 1941613))) (.fork (leaf 62129722712109) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 130307900350637) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 1974385) (leaf 70926084186217))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 114)) (.fork (leaf 242) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 134706483732693))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 2056315)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204578857195))) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))))) (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023743073)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3326217) (leaf 3244303))) (.fork (leaf 3326223) (.fork (leaf 3408145) (leaf 3440913))))) (.fork (.fork (.fork (leaf 3457297) (leaf 3522833)) (.fork (leaf 3358995) (.fork (leaf 3490067) (leaf 3375385)))) (.fork (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3195163))) (.fork (leaf 3244315) (.fork (leaf 3375389) (leaf 3391773)))))) (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3490079)))) (.fork (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3326247))) (.fork (leaf 3244331) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3440943) (leaf 3457327))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3359031))) (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3473719)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3350935))) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (.fork (leaf 3490121) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667))) (.fork (leaf 3342675) (.fork (leaf 3391829) (leaf 3424597)))))) (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3408215)) (.fork (leaf 3178841) (.fork (leaf 3359067) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3375457))) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3457381))) (.fork (leaf 3457387) (.fork (leaf 3285391) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3375481)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (leaf 3416479) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138823) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 102264245534736)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 138548129792016)) (.fork (leaf 100065759117336) (.fork (leaf 102264782405656) (leaf 138548666662936)))) (.fork (.fork (leaf 138548935098396) (.fork (leaf 138549069316126) (leaf 138550008840236))) (.fork (leaf 102266258800686) (.fork (leaf 123156980039726) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 102266795671606) (leaf 138550679928886))) (.fork (leaf 123157785346106) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 138552693194836))) (.fork (leaf 138553498501216) (.fork (leaf 138553766936676) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 33, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨(m.upC 49 1 [48, 51, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 0 [58, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 6 2 (by decide))⟩⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 8 4 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 40 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 1 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395867649,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,46181904453644,81366276542477,81367350284302,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,332092513292311,340888606314520,393665164447769,393666775060506,85771840229404,94567933251613,94568470122526,376077810765855,27651706912,178140479787043,195732665831460,459649822396453,477244156055591,512430675628072,512426378563625,398961164933269543421546539,58794086444,55033827373,63089512494,63086891055,178141553659954,239714206650419,239718501879860,459650896138293,486040249208886,521224621297719,459650894303288,486039175204921,521223547293754,450852653797435,521227842523196,486039173369917,521223545458750,21206896706,477245765029957,208932176760902,204533591281735,208931639627848,208931637792841,486042931925066,481642737930315,226525971714124,244119231500365,261711417544782,512434434576463,525629111111760,512434432610385,525628574109778,543222907768915,525628572143700,543220758188117,244120305373270,525630184984663,521231599505496,33021464665,31947067482,31946543195,31945494620,33020809309,33020285022,33019236447,26577834080,26576785505,22281818210,67385331813,65774129254,65773604967,65772556392,66311000170,66310475883,66309427308,67384741997,67384217710,67383169135,60941766768,60940718193,56645750898,302267762492004626020765811,538822176313460,279308438048885,266113761120374,266113760596087,266113759547512,279307899080825,261711418069114,261707123101819,560817241297020,560817240772733,279308974526590,279308974002303,279308972953728,270508584964225,270504289996930,560818315169923,560818314645636,560818313597061,552017925607558,552013630640263,379611858025047785011482761,30506011840789780536677429768097930,295012731564574974149791884,23909610725211147210895,4026765459,38390698135,40538181785,4026896541,7248122015,37853958307,38390829221,41612054695,45907021993,120960507809962,129756600832171,116561923903660,116561923379373,129757137703086,120959970414767,120959969890480,129756063436977,411265404080306,411265403556019,391706724319651455163306164,191337842970807,200133935993016,186939257491641,472847183614138,481643276636347,468448598134972,226526510551230,235322603573439,222127925072064,508035851194561,516831944216770,503637265715395,101210296517,110874169542,116241502409,111947714762,102820909260,111947911373,102821105870,110876397775,295012141304800008190693584,114094936273,473913975381508598435877077,494455678061052546466844887,24339961177119318538449310005235929,23041778044314926414897535674814683,2535534551182010454857556201692,2416735834053376898483818205405,22068380863841420033864592079065310,2367220645020199975997378334943,295012731600610359648588001,2060145022143449308805405741282,2139382855178826834701491671267,2476177510334592010144664064228,113021456613,24989077512599129068293972283920619,696978715322273227600487835345310192373999,696978715322273208257674721511243397075184,696978715322273219138007043993107734237427,102823137528,84567363834,116242747643,113023684860,110874038525,101210362110,1709784646780773366659653855012440492937472,113021522177,1862087914189648425101212127491,478750269027835068952154372,3723878398533872666537954611461,3070237586602510439716137668870,101211738376,113022505226,2535609513438380717716632736011,470277161668759962972721423,67797605706495997883648211980384342291,3070244840157428127491185905940,2535534551181866324278196867349,3723877189608053071708579172631,111948763416,3050424501049752422387882791195,37783526058004213338397,25151356591633120091278263918104863,3783299521305122734857978089760,20771099026356739879929592194830627,4169529558678970041954773569829,114095001897,102820974891,284125610047548079492993325,3723878399419406515654096589102,1881880445346907620353327534383,1743231160946945009770731671857,2535609513438380695726400180531,24339961177118580650671964993720628,309522645611292299977789751,1822452069906183584195434549560,302267909093096127126638905,309522645593277903078920508,23204007592449161808782309384982849,101212262724,3070237586602492414317411733831,24501695551654658545891650421952840,25151356598886822673028006196384074,2357267558304590876233798455627,24989077542822864908519858592584012,70456386216624323759461067773664432464,111946928465,115170382162,461828554846790351815905620,24989077512599129068282977166987607,30992789678531565930422283925426521,30992789678531565876414272769593690,30506011840789780536677421177147740,479948568225676996370370910,70452816175774495827795735522111000929,479958604479581744309408100,70457359891139638563532955323616924007,115168022888,3050424501049680358194627776875,696982703006230821012279327862065770959212,5397411943328352264340736648421506170493899119,1938453072505124126963317885607733932200304,461828407164757958756634997,24502240263406274219370601326874998,3783299521304960605267365433720,114097164665,115168153978,1911606724686883241928917029243,83492639100,101209379197,30506011840789780536651033703387518,3060299007143878265344639766918,82955506056,22068380834827200363113491885986185,3783299521305122776637540635020,115169989005,84567298446,379621450313938518376616335,3733773447659456241663342317968,25475914764209097614608468057952658,124241644672736649911964044204494490398138194071958,2337507665930509660763399033239,3109780340941191465814249509273,22717170333585490824875045145940378,111947452827,2476177510334501825987165655456,30506011840789485334737843195187618,114094018979,110873252260,28558900526089675536221329599467941,109799772582,461828554846790343225610663,2047364698541441415171450070722069500924330,2812866950717532497528352018859,3000909317625070300434263118252,116241764781,5397335743342004957008384139956039195459457454,34831632655246777520560,3050424501049698372594478256562,111949287859,2416744296976998197031158059444,3733767407458171298338078069173,297428516934256594264887735,84413117695186279659306161701256827320,3783299521305122770042350178745,32470161148251430588859,379620269776376397172642236,3783299521304906568672933286333,3793203040733890052314860622270,114096771519,127895220419994674564521869248765150071068923040192,288967363785980987213877698,32321614270791040504260,307104350097061633353290182,37191554706249824997832,102822351306,3793203037191682791817545257419,470287197922664710911758797,1911606726310358865399400894926,2416724951802412891149093474767,374785156793719442012574161,304683842775380049165947346,2515798844556490182546337698259,308313277087779310473712084,304683252407503299255603669,2495977294456364983213965054422,2495965204165223114235650642391,32174472690159777059288,30108185147923100733913,32173968282603196322266,33945288098829181194715,31584104809011551474140,30107896891158669955549,31584104822205691007454,360275537912893099765469663,340930363831955191593767392,340930363831959589640278497,319167042423477278177628642,355439244338615427194229219,423142632912737698654917092,285340291935918021595533797,3723878398533872701722058199526,374785746963422407639732711,9817835131486121562256441344725480,1257819624170995367112986005993,3723878398533872686328894493162,67796956609947007405797159546214552043,493256788495342665231176172,493257378863210619048628717,493255017607924786206937582,4120007117861997082942353641967,4090253029095270880087980478961,4090301392622498481251604566515,4209143638755366494641562391029,115168219638,4248709354123799555275068379640,4248735956100614165207198208506,105504412155,475112864947218479671546365,475123491568991181428036095]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 14104049774677271919173489177472533919492449358397756832022417843734236967087228289842420202425835266973898511076758162150811578110649983085580480744229455056206230043788102844486823997087515217617267864127446923640909854345654943935164999601889589032062054168459569748224194372102629876733358935663387651109780670174854301843359476807153407609004608245243018487912480757085586810454184500469585058066396765892380196368971659163256764969573118731289732733868361435351817938565873489581140188123300620904488508182777980397345447079125140496292243061262996260489041702265781986324004963643349948718940291708507685739908780429536434841035575356900513568451994242585726406560538038291811310533451557147315171308975525562471618949947830709125555109457558172289301516784535158499192229904382601567135113313749190944048734406263133105776567333426998991837074318892175133957228451272487990284468433611334266862208011228037638471449302576681923963771613162243327780888410720626607714024432815229159929871922398579374714954033222557390381995414265789001956518114971280910259648795243582763792990681334288170221111038674090818063911335324885957991295459483944507277057891032021575569681324382869082841280877600208470306936443052030344779794288606076523123257430225503738519737445658725366116519050828773064417996367971547884777781799995790464746600423362491623220796458649484167230629399457895466993100327057428981362226004088415795971475391681275498169587556805455618214048906410581807551358842990553650090785686396453417396446306232040786849233816051696896735181931168976667722968587249799946311766146085418756341322544340084749391483967569017461224348466110624391008332518760569411223916012557259700781167721356853390851575044666503267893588006716905412984089700959273024229318723783591451192318767360968030143204199383625204180580738815246689845935022999285773843430126262524806361017656367632134165484239950249425145784883059154849753216450441923495549726433633871748266889138120583891542112222025433651951755050719279276807607609577996542304548255428993133602253103548497712030254624021640809490324820245696523689041192942334954631362051468481885749121933397921931371599138899443290209826321681847240436103722072851660298162998349628658693224093364842031467609967208728474792904647464934005947986591980702505808249916567824054804065134274290742613386864258010092092378287358941835790316885214459055195212161939043521799030790443582047817665244654188818172090265636319807367786485385338829062626248368082799415873259872975258797894783574575637360285529703421749482570396404491096185938377994475885937293113064492137373847829177385869105731983480108801148611339439612278079806359308833609446215355614748141868894630647113230102737541928960181580981046168133121886585616128852559433533138821977325899228781573706936861033806391470319666001945647882302575847062741825535168891061313271389880040964258659710265432128671153540765736196386460090289869521527171964807781745773155628438698369591035641456385246972698535994043786552458178332080055020996558709452976977839536518246928235288910825466657598816963464867118969636995605583622984518506613986013521743896458359803438442036813763602150400652153666267615785091700124598267831666477849022139238378061931756868502963379885776138393558543478050001947175291130502464371883431722679985393152465918237668631281473505804565892214166840178249630309867713480400830571724349946054291988858820783062922179973516365275313828998339536927724651905825502591678701075590346213486214836600346887180935474830503247176497602286652852675418239767888485137114047103559342911694075530056541488768490958247658959898130900913386182891559625857939061094436130391253031888043848250973537777500574260340312103848486446487991903029547304520865205610113296427122219999096527609393979022227518323485879296166611054459949580991501331320938228371447145586981713253994378854069614505196932107451209248298327480855141844021574317264634639262091828824038536346409433511680036185451937647634792948482681833491016330862596330210530981483354477010140271857044303012669143522706493157615726254344180851261986890923428903624246947779481631422037510445915082701118504898257639296181502078528196160229433689709960881133454818776438899389436257728730711234153435997533384622309247072597918586003504633373090135976001002710974607254228877386594645421275000110480747596576992827362386140985294850)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [109798789635,109798986244,304683842775380051581866502,304683842775380047823770119,304683842775380055876833800,304683842775380049971253769,304683842775380050508124682,304683842775380048360641036,37192851901291509453325,30255578934535570723342,34682797512225863111183,4863988760683450898,4863988756925354517,37191770905423170638360,37191482644260693348891,37191770874636845060638,3070237586602510439716138193439,2495970037949571827925086245410,37192960029468036305444,167501714003133503657417277500653703719,268409573888093161519682091,167501876381252576642141175260605452845,1049896470536797712518548263473,222468326869541567297983030,1862074615562820714622403908151,264782796933714012697236028,2416739461273719729718365950525,304672330313410111369286209,2535573237251068093545686012483,10304612958346393861710747389563462,28485213877015359722061,277153449228916991009379161167478526544,304682365432396758633714257,3842681951956134581177951195730,24989077562165678022353925388538452,37192005138780329480790,82955899479,3060328028448395935792596390489,2228553227175809090344280789594,3109858921414632362678089486939,3050424501049698372588841570909,22717170333585195676965467746669150,1125473186273193690495435806302118689965776031868654178,2495968832713587438782173287012,2495973669155005983987504910949,295012731672674566862410342,2436538037945628872629344211560,2297893588806168727225953849971,276876482852898336196399733,20446521034649104544788236761698937,34978918342278345527934,276876482834883922386096771,28042438110221288936069,3549179592655147655,227305653569584767202824841,14929656121781454110424799922885260,80427705397134307838004756502717174414,1372175371153080703493961674558696159318673,2337458099824385562577063776914,3733723879634402301873660105363,22067737067318784428360186361942677,2228553227175538874366101295767,30992789678531565876414268742537880,2357324384901914691888170341018,3050424501049752422387882267291,2693894148418124077380078539422,380830377250577804051321504,297428516916237797708993185,2287990063768852693607158780580,2535573237251068093545686471333,461828407020607583086940839,3050424501049698372593137062569,204710522983212065327374175346648453802,3050424501049698372587767829163,80427868191265314913304215336900891316,84415795567535305761764876140239884983,31288920883831541240508,20365421138231644363140675460993726,37193158115275281666752,2535609513438380730910772794049,374785156793719442013098692,24339485792427016597706669793252038,2227012519653604516969650643044061765898953,20284568800803837126079475362960076,2535534549115812973623949169359,3070233959825051595825124315861,2495882988058697252409719001815,2535609513438380704522493203160,2416735833167915194939288621785,2535609513438380717724418380506,24989077542822864908519858592715483,549962108707949380422198944963818795700962,302264220284781517201019619,238184952586128548187149028,29856974740725743968868964479963878,302267762492004611255800551,285334240503053958726718185,3351078359224914669,256318840042486368486101742,295010370201167567222084335,26861197825991664898801,550804898609266247932789832295062168526313796029453049,3723878398533872664338930373371,2327604145616478826740408554242,3070196483124643542324197757700,10304058361208794047365393947497227,243021246520722781740602125,4090301392622498481252409873166,233348511491954676949619473,24339961177119318538453712347697938,22717170333585490806856248589947719,30506011840789485334676270543049615,2060165574030226926068694389648,51428197072927920811074223175944613085830939800469995590947729,24989127097900103606012242358473618,5709682301696517132684382637595283649372754840,37635411574486292730780,309522645467177113512547229,2495882986730441607110083875742,308303831273890294772241311,276876482798848542256010144,2357271185082049720121322574753,3050424500459348501442420970402,233347625940143951204357027,2971186666095715317053902721956,3109852876490368361153159926693,167501876331728925276107160927078323110,2268179400643084937144448979879,3723869935610413561351290262440,3050424504739029172934121657257,10304335654941447557899518831367082,19797969280835568923860868998009771,23041778062452503310179474363814828,84415876746694950045558257716007769005,85080409585238430070539486083293156271,85080896363065285472934564519535350704,85080409565416877166995646704291877809,658863766751411233546042724385090626425778,128617809089700860333219428829049656055407378109367,167497900424796278622404782474393424825,279289906552890390252819426,4732914998409410765313405491940431907309776381919142155246,3070244840157428127491186430959,3109858921414632362679431140336,3733781915305984529824146789361,25070326074265130502578714436211699,167501876381252576642141181860091139061,3050430553942991833952122868727,374785747035486605189780473,167500334422895903351092296295590532092,3783299521305050719057461842942,46773717442733086181584741027921446077639446303743]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3980927985706966647822602137641811916039134260999727588145975148125223341207161235707404630838420399133874542199199355345852155463811471147083342835504241907718152750547545931354756082396368254051076574077646104369377286225043738793230672938127629718940478557883681448271425808097000972419264120165058248213876181628586287037377941577418634296710879816829133284099928929533650016011524754198296453200139584674123554344450519649985438330663867313300917657279588031517472787713479151141407023684839217279050543159834665364187939102028686114691735093552904617737441511245480527301574313899636747060793550132584808001695213710229757064500678087093362461987480321377276764398287962640853128488405916081445170101238257987704497947604616813739920096441392020802722373841031013991700050555043570737911587277203605815620932626807592519053242507141560873728944934034841428963438746945544592770940450122664796714477729844086479780906427268873126958148106433972699805180070703560369583068754557106369970306137409509277596135185389826133482331918555565857361762535403578301270182217800355174952154945679871428794287156800767533248074714158052202659033209657585908010569662986853084207428159109521297530300070326678782149320737231221778515524593982108104817594220061016065641151721157046236844725925851829347345181495896470894613145879015752693159685283748048389329511818115628434301525038637349563775353694126933715478979568161962167680097150655539223840649615120643965670521332507173417785448506038357728717995812213367215747626512846142510822742522654110820923643118034948265573787186678992590071284335604613757801933064848722353678755883887585747569313078538755820418710278013260286657939337628577075975919763479812421225113935546803995796166579392036276592562266012544747193541991786331994358536483009283072925361383821639541157812201074074639548121649121650786849118822626286046229396323395146628585990963110394693509844590715758122759499645431292637021247709621503367866123033463333624400695252302196675200809029751805861294783603141728914338901184097436058542899046979211219120805969404968195699630706847338046584439515667241252569871666719322394770115070109896783144654589570948404210302528480415796736177361028473196560240378678238666775242748519634484761773907625844788836626244633907328340467052504609985931239699296982305899923727056338092493769443127709597574686052915447302960183154946296081220003109224437363932233880456841377097469947413925966566766999728081880680117437093590338527353032398982103878605084256032439077808493857119185668057041180484530142622949890440491868045255239983500390766745328087108845810472952359696708910232716691175870025350907375243693573206331755715097993004461600864772836354205043440049546023393605586602560576538661768258356430069797820786621603760660244821304843096083502628691864086801052770510081091869210829088728202335965012461032846757609751799708317507315788267902043223794369884036729940935547486347112213260126850740902431605404734616609949098125499191895791150335114159097091992913563593493201642808477412415760163668899103588702311344409519270090322305836829743037514971438670091316936398347743798512788069449169253517828339097645669910569373402431147028081780499447307724791543387203425646255562776523800558534372133316451953556926035492423356152041640760640413078453555640888173641756720858333730762754852458289168654488011502138418795722960256576818921434702482567940096508891660422592926422776767868733575381125445510524587558628529563387859628186549269119875689973336624159763772477863489543813446971710672353297927165977691502)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20446382393828070763241779157144582,309522645611292308568740873,2228535090779487476296339297291,10385792183276066169276841876657166,24502408684908899866776931010024465,631635859755516942799583328910709858898963,2052668318163444066229437635533237417284632,23041411559657060924858603296429081,2535609513438380717723344639005,473913974660849086315435038,154868611426354835881235007183481541665,83492836386,631625224389681438486269991882342474847269,85080409565408414686240325498412241960,85080409565408413653186580194609894447,2535534551182082512455889359920,24989077542822864908524257444402225,2535573237251068067155528160307,2535534551181866324276317557812,4209054166732307195291261735989,22067737067318341706502417332704310,2693850619857224027070871639096,3723878398533872686337485444160,1372100924161159836550294088431597357503553,3109815400085126236027799540804,9220247495771790939818183962456222376285016397870205637705,23204007592449162097017086804530250,84415795567535306647334745246839346253,30107896902154591835217,1372100923837037464812196194858901612663891,1372100923836958229393618255668100387181652,3892388151119561121088099456085,3922098712063707442727365252183,4050844476148089796275187356760,3932002232376693289884871431257,18243686651395024807467876542607711068898923610,1372100924161595632552470349621213110867035,1372100924161714489304828113790145770230877,29856974723800339718409384119145591,11240267116250159430241372466419556529138242686,1372184674856228984961883449462599175771267,631625224389681438486269991888940349920389,3109849250008075445639590810768,5709682301696517112872505862614483629014389912,1911606726310214734813867054260,85080896283817785163665322033730819266,696978715159825730691829107295517210875083,85080409565408418080531313656492627149,3070215825937757376390993777883,309522645611279106643563750,2535573241531253187990619428082,302264663042668083249222943,1822452069906183584194627409185,1372140806681326351135972385746960523334947,3179468063895388059626582363699839319583526886000538248476603610159998005403653413,304682955638128525574444327,70525840039762178917671576989654463522384851473855,421299791009903814976821357867609197577400961447380875489408882116,30992789678531565876379096182625733,1372175367582841755447956450658927129793992,162183666145628870042725544627421124044,295009337021345646195938765,1260185640645902907242815131148271986925610843676153295,2535609509748077058486101317072,20447006388150503573719355293046225,3050424500016482519689223509458,1257893374253856096694876149203,167501389395407051397284030552603497940,34724099332255402363421858569459157,33507134947786305012361049418700246,2248712171553710565360928662068665895327191,4090226434055945436083524834778,167501713963502495372234733483242427868,85080409565427763254828386959087801822,80427705743787743016527402101680018912,1128511648444857147487450960431479355371044158845425122,50621662796292712568106888819227711118489600298028217414129123,170161874014238624262161927229669250539,37192960029470453765613,29856974740725743986920746115438063,286550102550648480237819376,754361753474326355138589614596965413992958482578281974,7577038129352015068451394471983422251805717431259239454207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5628980359086881650097931751994137251133314506084562433297556364138571564838232235673300668816369149145361933777949915645438962854008156584284301609161699804495234085190139331366241310439169524718024124121614002371210948322205598532932073368921847944397463017873845448014701653449046957936521366248875996131570471620611442065533406947967301088103249315500464431716004461218578868759084679304378261717941294533151478895070955101366840135428414718727761865432653179608257218437070932399191401441888407808946123188727256696028636743753808077823462490850929082049109464299103407320771375813460277200626361658407095908295956477801214411971518905309560356410936238725268236488142007504555632614086414617235000274295175422302686606005027855925771173756958939141731028224421818378674129256058216963277511773896752038819584239677298831805159164062888372660337453111061393728132047206350258885384163535531112386173379667346109971275598903806730735177206824787833170703785835343551443784520893631007681352428070291359816449157387819485592235461474756253102124471801736383975606064874169145369907784142860515362806307012216986324083537052177244645155153462786813403286281638187377687921676792359419294306989406647395111709053975971538743427648440137944769129972942986045874915626284043741838204862444229056075579928566531191256089792188374137450046346659296021619576225675402799750984098887188629732566640576188808062733455281409540502590548145863493555154998860088340264012041471697163584257850777897917279914653608616867067751234835063303030134560668386675067795426934941977277631429378479554414633995324248710950698118500016044507105746637731933204281319344511417026560248110224936710731653478473417698766103202210906624057513088016763974588079662050699576242217008622472653789742332644980910202226792776054215297390198737622575583449363569566474171123851797179828816572852315121958949601018746229180669997421150251636999283116520601514505564054663840490559608834912625508281986225063988392547685339225601833548894480455807484782833393128869198780936418698816653332342902492919082363115973182498848527438087357289952840204377735437245778599912979809551674666600709244987210438300699421592253420213743078876719710091663372214528168683217874256440346272549213944762986999289153618954536484777121347285460530233792366086565180895285564533491508157795236511099647056136842279220083744844736068265853703652701395103580145714299543877429378216185987294828178351707266822684435201787103185611626162784877361163811311573810804545601549612889377305160990889048210012465688688149883424887623764022781902689984814740306045869810177589489939074113943034052716332561247565850952731653203118405965768410193875088114963839825520165823837074680792978357956480764117586463643431565234305054780165089949560513921619274595129689464922172255587226846888568213942627847772894219855289517538185041876306651347640309489239653140981964262242237459922334703265249705171226627234453737695821180180330227445121023246474162321230603587410225146090071968023713270899720843644284677707998837322204729205385536695663808984408390102718336835891068644218668017540150146863435000873678727246228037867136445115854244625617264655629895925382163862195441664210488072759881251798019882190703714422384415975614284904342225176)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295011108070930515604149780,3723878398533872721526152500869,1881894954818214500703236724362,2416739461273719729719708128908,307104350853677382245062286,304676167236309385425360527,28272990844369573378074893831401487512884945659166189003112497875980555949,2495977294456581166991195117230,304676758108587094577682096,167502525319324692124102191981284431539,304683842901518242260326069,2971186667128732985183248455351,23204007592447390921342438517282489,2228525421439308221874971383485,2535573237251032062549644252862,2535573241236033216411203049151,85080409565408418376039506800398014146,20445897040322981142297881524442820,307104349142298527922689734,51428197016056141954565851051210515932826420145994651869550280,51428197016056141954565851051210515932826420145994651869550282,51428197016056141954565851051210515897767128565234031050233547,24989077542822274594695100035405517,24989127097900398807960617239746254,24989077562165678022358324240357071,304684285695398397062026960,20447006338579084751312326449567441,20446996437478393301206022709712594,20446530955096003778056509415888596,304674249513608435482367701,304683104022825808151582422,304683989790813713520269015,304684285803537564677052120,304676906024916626938664665,304674249513542464784701146,475145037978462050914014944,494487851092296117709313761,479980741256920567612839650,167501875925653161352408301099799680739,167502038234447592137186855295263315684,167502038204737031194337728697684334309,167501795202060290179833856475769738984,51428197072927920811074223174646499223265610000022583092090601,20447006338579084643173158834542315,167492788593891581610143321341747664620,1372184674856228984961883449392225865570029,19797741476888418943878138688870126,128284782083488900634317000297932035836,30506011840789485334737842926687998,20445897040322981142297881524442879,493278925272831040371824385,473936112158996973576525570,479980741257070119450056451,20445897045159274788624350966847238,20445897045161045928371370997323529,167493032161148778054734649825089263373,696982702843813119293798148591810379388686,167492788554337953285594479640716252944,167492788554325861517920466618209605394,3922098712063833585301593691924,3109834742898240070094595462934,167492788554277499762643284592232109848,137392394181665643152865539381249867500814868813597,28272990844366559927787410387828509074933276818036896129113852013451056934,276877220668611490638075687,24989077512599129068282976093247277,75533640972519852654334142643161725728498844260555926432290608,51428197016056141954565851051210515932826420145994651869550387,3783299521305050683868794787637,51428197016056141954565851051210515932826420145994651869550395,276876482852898336198137660,22068380863841420268078161786574655,77099524101784477581073898901311264576,414705920435553076276213710365892465616514313830440889644780001089,137394892540250753253229309199307607359120286193474,3070244840157428127490381027140,150548407276228879517062472693754154536023679080261,167492788554325861517812345034726577991,4732873087291306438707206632560333126867436498762851751752,309522645683327904588470089,1257883702847082989287178278764,1372102919464150622255408760642909025605485,20284737160649179937807856760133487,256318840042486369023072114,2416739461273719756107987195764,307104350853677382245324662,37192779834900304762745,2535573241531181121590287439738,1157176695253874464068139431562752197626317509796949564993137019893745780899457337938311026566,2228535093288370790901613991815,37192851901291509454728,1372100923837037457555837372096115995383689,696982703249649508478309572505889267947407,3109815400085126236027799705490,1372146788856413821261673281623945172096917,10304662541230402149902887970314134,3783299521304600310704133347226,43119472575099836357352784507198498557807127041956,255111390376796973930780584,642526221317092234733374724950148107409322,1372100920348155973627531466638305211750322,170161874014254340297492651642994956212,20447006391779643098642154321221559,304683252605699087461652408,1372171382901027379993014997335561803274169,304680742713457202197043131,15416493386689754228425211498796988,276875449691088621100898240,2525681805752205270285135583170,276876482798848541182433219,2693815559385141724338364520393,4120010739916512912830595536842,167503011760399217023705287044657190859,20446530955095117613553903001311181,2297896008576269410524477953999,25151356591633120091309050243618770,307104350097136416519591891,26566248156187234834388,11330150702989952705340759739331250743233910747,167502525240086848166648631282459645917,3070196483124643542324197955550,14280549670477373592110422978369503,249915310134600848526677863939746568162,271415982100267187381318629726674633648636527890861344943003763589006965053439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 84806602663595763690267180272383719278363493635435760058214698670773450759044987267814209256801067880762335921860779409983820725519775367852744251839363960848475904096383950958005063533789389218897024021179809469961973945284589286431215089031127995866436453278667635093954961819450516539500272733444371871395991441562420073553916806167785112413811731012207161694668028504361650543500192682260348502371909104517699193910294104945191739908606278852416750282080987988119002665636652271827483383732925029739202375130658228227547914413373391469025271548681635143286920818018454698660219547773188400126710507164623980318935532758542227954849811119533040302339899051142100388864144725224245395427325693830181467308210138241787545829317737578198709495956339588809302604147994467095113341310514757215754145756951252691986684621480730037843646276190504842766598465092578195260507752210546987860287230687721996127297061218821064392803571910923071040150477497217865614682687424982672715362716109741185280937300384433455354223608731042630396199701037886027516697819229155701446372642233842065433288908006219515188405365117768739420079976965172355672884393186693671902649503222711858153976237436140325855706645577592296782987970806285374080062102677894100034600586364528251514881279189702622499735635776786493473911927288977530400179603366242321298415988395323706902052965177372155719542279464653156267230279904635007017098369381836959322231237419562973419297036153151761838079383366732636365689731544732419781576928562210203313395450672227379867087299115655260894757753780965176418349984602898043688535751376790975123697967366656902677373727223809316018856959659853074292198174725072604427791672217054060735694544283478889207553815043857007984107983131005541978916028838989757158519894545824045706763721406126771931633953058267915895686716801400029362498398113739870871868238159275675544457789558708071574724162559576980042842134609449378597829331297042277768698360775536543696430944771001537083158452471724296372760051877411743399928258918697048014909876131223639096101044672095493003712308981806935941831599696831337486262167325344897802791050689682939831819901568425695235420505473243138620795347450789545582602725058753958134239843043916377121704460422215179842036200175030133562394752022638234094621190518441414838246601979558618812551821112037334033574517319268174850687629260807011258547748525850119570998577078321655754349031054719351112942547200942144523679181097024860083723387439639994624840033924449631379634933964332292432765457318556074910594948078921119381814886894064536280254327709614191222474278699189497523881458401406935158721005856314328062195775156031540368086293148747349346762074370914169796741130418894428424443853286265776454488321837756069469331520101808096490966204103967316929868066692856707856923381233803374964172061526906564370418589168050431703552940162960122665532333435578807982203080812735111241392815745235931118274564497513245832314722975140054311200227719740223807271614552168595204790324801433677644527769249885734194620755391005905140854005319432821330774342338308476231448644610865289520743336208440543890460810088657728869722327516552565128446017828481277142999850433142095908414739121878651559730167330316302114907294185200497048481344007511456087377130582833637628721144432297320994483844917857019689739745996955848275708667453197567866642323563294362993356068007599258626759832604434832788015680695793077995275152091707728547375349330417305383594887741064849659023325)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11240822525537466251127366800053428488131975190,2495970041049237440618022443031,9220415157778302325968523271870327847717126060376383723548,2515798844408826149139566336034,304684285785520988621412387,37192905966481296627749,2495957951200529159431376115751,167502525398566152379191990199242332258,51428270752440096503886991435604418596942484552659601586821220,180784175798904427588505267738562009191,499305107032317927720130667,1143477425255743419314777835842115512561803876634663020,20446580487207193984026249906231406,6179764406612671752258623220938364988709847768530137192569,2495891452015462337472986749051,14006555826428095419675884380261888324557969535,3932002232377035622838501447813,167501714072466609666499626771731060877,51428197016056141954565851050966810066245736080014315955329330,1372146788207307373584960734165185213143347,414692058951888551401409318019926585612520083323484541840721353030,10323811947201742303986533131418550459922636242747086772551,5675697406797793702687438749999235023979591336005366054109040831764815,28272950307354357446751217321814144926600527261112938109843246161799420415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1017544791809256749155724360618390973014984842185908880305719774502576475992968484436978036691962225637202934507015498290033934803995782050642240773864098550250501573548007250463497777320778536362237309304979782349257283237112787759039334524186131899652332080025321730949683571343970300412121150806947282897609011938092857059106699713249663606926863325374546497144988709505492595983377105581994858632952323983639437295375848494791429444863490773881514477505423775750915509983203570368076337991886369535613748429926534274600679300477061538167710792122051642988940512353066350326534740576860417654480486884681297852062539395024768349333554599400567577909536386541270692891726801144230292349722432683970894418408227734210683532778537779374035776265042830199898985213975760518130937581926032343051931612979765754456535472941452931541315472528057793075155501593680371403156331598482136927104808211157124672441482822109604277255915551164591827882443169503770487571333472525986244364372772343759441678559984562397340922672503017060392910926346252536803353866720330946044215846429741614414891234387851135413530864702424172806895537534274810902768428201260075906858679600755573113359879717368678908838780522716799111601382324900298351972485603548338969041143508027340240681932317174383975640723138688424029734852607139822711456302744212826257361366634082220356980278189409301045791817254790852912659610658921909043416561033076260560515896434039787022569631339425823022197931216828697002584769504239288488351506793759726590151948418800418860536220204840743836107400124217793774408050769927550641499676585027637561803646254809664807726859695652418060031454998667524081342440275726100570330142500494964359402270507503279365265073194388902986810764177966265446402583590637348544004708433756119139579295468428410511976025304209006853063640379691265048557952923498085929984066923049553308766144028201469156047357378849136211290569432516793670536144161045634842161584937992879250340697332598376375177899770321478389011270935133194327189903775722967093520928272302171954204623102772675404339948284320156300705243967119718996853056967109309537788635263248053963079182450173614700760683885909391442099332277381853065248192753020187604214939821384120613131388672891929212356282556490082522254214527477180270730262958274587497670069341919414391366006349255672983065967217406216593290518511697326297155356446499560871665775773686686783516690417270821235991109200351580487488392240731329640135593692169453013689944824437816882888408267415214848804695320548848112537714120213961626875406280710179500414074984093445531535186823304425134154466586950947962079031450134589544343376881504277770145901627707499039055406684042481022245862361025112152218612775971076822827002479405076780520123653664547826902044602490696221262681017284275928890513070147834309017714109947291941237715622844581468463004086760931385932559953960296817409432118235213723864318)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [421299790568545099207623805291094565117302298736014478005994428960,51428197016056141954565854375091801767172911026323900874791457,51428197016056141954565851050967008163249570508254602791131683,3451287886748713234638860041455931101191819990360790738119923376757285,2693894148418088044185012935220,16459322057440978676195975330284556166431152694,37193158077875511761463,37193086117038497077816,37193086081854124988985,304677791756897726060436026,304677791756871337781369403,304682219479940147269474878,20771683423526272224665598271822404,167498387232337327057662029435059968585,70525304783751166443634132035975651843360341793355,421299789955531914891803451809520108062685069967657433487388416590,421299789955531914891803451809520351481316919803272315885082810959,421299789955531914891803451809520108062685069967513313893749070416,421299789955531914891803451809520108062685069967657442284018506321,421299789955531914891803451809520108062685069967585371488860871251,421299789955531914891803451809520351481316919803272390662610917972,421299789955531914891803451809520108062685069968269918633294994006,421299789955531914891803451809520108062685069967477241117338540631,421299789955531914891803451809520108062685069967477271900442827352,421299789955531914891803451809520108062685069967477241117338802777,258751222339935728506865553241349259748487366023125924073544187593842292628058,421299789955531914891803451809520351481316919803272386262416923227,421299789955531914891803451809520108062685069968161832241164294748,421299789955531914891803451809520108062685069967477232320708713053,42186924959463241586248021484114403156765370402636738804031932751213468255,284080741860598646255771706211999739591390840188410654205338548071401431931490,28272950307354357324133612562215655172791895711976708011419265586875505251,28272950307354357324133612562215638837244035835288798914580384830353873508,28272950307354357324133612562215655172791895711976714652985729062836607589,345595289267922875074543791997865190660221914338400164282629881425077879872106,30039851389111849320362851166506838357792475762978702355240780157614955115,3451287879315717446793653877223590719334948207028407424228943748569710,231612008917846895199302554109670691777001606733759521044739593303342367906416,231612008917846895199302554109670513354703141562656124102375309374130460596850,2119690013408753487928242612153133135859608502461447886934008359185801758529591923,28272950307354357324133612562215655172791895711976713619175407607326743156,28272950307354357324133612562215655172791895711976708011365209199623445109,2238261112787765272041979300802029553501356966759063982966737068204792463252560503,280462239071932515148785112930478242470975488147933560055416572943706684463736,284080741860598646255771706211999739591390175168734832517352972968860799539834,2015940301452118176828723009585348770423078596201033733569845808172695882679196284,127330048468865633998866415604519072280829598822615392655613648755410961743743980783180414,2104868625986377014914025526072021083654389944424245558006384703965094441199901311,34236113167960512103123182730771269832882750018058292215745315044388870785,754366503756311569885874595929322715672817675146238611,170161630605527221030866559915356199576,1393964073295515147679247379312115399400091,1393964073295396290927332967632460666772124,231612009349214270601972694170821011708001013847181594360256336106477550181027,20447085616313018594696878391958190,170161630605507877332489187280946076338,8544974905810512066303702438971154790323992355961285993161190702457901319438053874875722321795777,153834287579858235252045332731593095227683277544131,28272950307354357324133612562215638837244035835285171546825730584123906759,1279385923186526127810582758736694004212602980821030379344325660111474876537227633049821387468,127330048468865633998866415604519170378506069719214528697231916947025682460582675032447717,3060848114729659524331027578303748450890986937823774054723401696234025238286605031,20771099040865620728869996007824104,421299789955531914891803451809520108062685069967585371488860805867,3451287885542724985901635150316724693737528131383987778335928616786788,28272950307354357324133612562215638837244035835331115007687773591905934185,3451287879315717446795115691142152409835640632012900547543259824429984,1372100924161595630128420514311198757788577,2119690013408753487928242612153133135859608502461447570010476198486140095597943714,28272950307354357324145587741836512543367410051127055094920186859877211132,231612008917846895199302554109670691793337154593636166643056185304128460692479]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 764148556746438474405522960344002408259720859173626244532223086453008436785808928459682747586626024090853265932734304968680640263339616084402674366546766393993912236577869133458169813785136544758064442183609894592391434847922606952515477658673803945662989783162222062238685866229235796913458230646452197684545035767507461897800459083429261901570852266903127089124185265706196227088532057535562636935073228411659615589474499314237739747276614325787524484547803382416136950199658956085147254020441976904213096723007152060341041711076540862826397371887767113051855113802403973029318599061646900060495268580384542984579590131498308505066502945093654613460323445508579454215108660438908016870642137073135692844212265345614252866231424490522278276141693795294432331443936787420071018944390931962143896772409828368691161137396456755581614170486306646127831356993529920531905772298198927964144856056054271650631768875915690801369616771240637659421980253763619043475620327970091226275936890198980085345334844355428659819771525933764399615629534359513460929652176332831386560958396789425717475894791238913345083296473257166598463285842525926597161100319866492858711066440537329258833043890953496858471016031464198817810187271453318738199641580394814195898545635705952264135851858582916883778467871314022372182932432623344929779517116916349567971159742094027326401477341668427025111594401039558435436259798176934892087866476100648948439498455702490506375899193066345314378194991235306801245400471325013904273566713839898157841253900343180868045299782162915643682806298316148803959175813917499976073271379445396512261461244854169047230973725876340828584239287315150850415046016079681431735988429838491059351233131728121492766626132982576360534585700709636510340117109754926807011162549499592235690387428402039933989614383699576202868011162144864429204539959497589265667634191131763068241158658279192865113743218893462138567429510514852603141418128749595543918379944853958702991338924187842895280230788939838238240470800517529822913623545051088374312162871953461266162343057153456511640540378252239444930964998944682173555896376464728938913136614241506484161635102562279340007885231385493258969442991755181832236997838459239838405683976665027896967648275262565993377466472582813561954371207145550745074308256096265820647947639414105949487285492275871785605321341327416291092645916804828906607475090732744395933950143492478701802458161625596234485926882610714003901782077428737998625659140365707019006800628294654250579164266152045584389555817747358552377880739232292857016351742433259599423997668503250594191618349826130463428989595790661154734806847867946049424339595545191773607529160661977236862750547810807681353067314470753911145165028948362907889640869288397188843184273610564208279734799739769117314919621593637614760249518594481651546217659153593132185456967098638596393785286342942990281949951743067915958232516075904484501818309287730276006313247527312227497379166894933033546342978610389592175372679132699091282369794953178616370240927764373007948884969193212903365512506232053451932284640478450767109829367407444027984781862940968564765844896088604972152344363123773683133661946585731766933816952277097154667654836606551809368127932539319367295777797443242500206894799055861141452887005231754571622675905062265790007168044519261063144957827886)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [231612009335734297268274750680224634419255486881265993235980880676134505683968,421299789955531914891981895891376026343673090215053436914955623831,20771683423524057750582270577483163,231612008917846895199302554109670647175511209672513223461617969734227336273310,167501389553899653055883183492142341535,127330048698601662836836120642811830642373988709578311054032427269720445804287367953948080,127330048698601662836890050409575210360257015596434585889297715337078811635344657437203892,15543218807234574462758831423217447971980086175553842626888936627793897833723044208056,8544974921227835981494708575943258504316140621223011902436744022797514848271271798942848921804240,3451287879315766504613548039232596663053124595300144832063814291594734,315253930407513794946560225597786835378341770466818253803960444475237163230147064727800427356588179179381951623110128,850149666465348392709343169294503105771080219986894325,28272950307354357324133612562215791285738664087362093804056158059837169142,82031381664922603259421561960284826733062376720291947655186539198178169534323297408052873078363430399]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 59051488943967375332817229021210172259377652388133005614254868206145141718751382665192852361744012033870017368749481014177722109411036917054765108810820252940543161778079941923887242553956072579027720832100535658665068929540437226894484755715951143711785603854485027485707404366614027308155679679301628165166086783282769248720666994648368854699880766311015311229159598488144261730779788636858734125700258351943376878074960790012883026857263447267155316618888569244568203771198712372356462216837102589117691838137185056552107646328938503304437781694949693003031300926736413864361561180289883053964923947289417536853424302950424940544697965973292737541730982469705173436449687923190757720944401292915253905950234390212956793974427602944176379599405812491706080119040704398667331526120636233506625130342665037562270549704952335608742708985115822569831456780757844879310775654472279744662459781576246094568900836959043534186441501858991642549494478978836253533863506733379388385373298387128660137662712583254717422693133396631881021359730399221381937808643060473038406983218200475793677663595735939481426974498492490516025136792479729062515877528976352702887244603981486622107619225792505673688605322654689810723279140140950222828860030704089910475126472767721443047231689236828690849339044247289382851827875791335532689971558244248812692833600136650637133127167403185953577693537057696908537392604099879556535771752934326067121375857605249932043826406979261208002960280816981287134302835307996066156714915131105762855060806129103669168826636178422150509686268700963285537203881995378458473805634686133493724792150968492249074879826022233517925747784938771686345248884477860805269382436022931417000776706607078854545334468215186241222842773678873387488768990650310257867198381718529799041320989253469857868251756728359716214689667009277095901943496392844399053786197340194099462199914443020070350259396152341165528583535211200388224984277422669294764143080585640474152053936700368029658782797180325033439756587789544918253772442202908714769343269089240184571508020945657661352125504800530213149622969538340488280406992042935048123330785740249907694244250536877613742238014334342080243699291081548912607404068350062144733447521287788181139227295756129178104723002523706611283820519070490260649873015979946812448456386612499103939813647106942639055180902592188866460365970441562337455058578355567819034585374099818256345358108225412175568424848064872269980180583075250308238786834927310900257593877838652323875504529819633091517940894838051259759658177201445782850435469474867877408543582888550878973094800155419308646103432097720308226789942359107208575882204588660441831987607779551416391234310089476569767182185697409524286031297013328033866754736404424515232590185914608489412623527362235501493364849913810197939197)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6277856081061540765940873263647795116062061342821321449132]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 173 s7 7680 (Replay.Compact.unpack 173 7680 9507370836860040244294432277265179664825643141502993814670694265831508503387293521341712321591950570527585539004571030377968873110451518635618936728530288804307235537377130721113574000307765451493459565557026427179930482067725817626393766736018217332081493051395605562486037863275572195241667148499627401455067078336792201937528722607703851611113377113389712148187029957294714089300282663787954411414334229212254022344627033997859576769087251695591107844544268372708868687607364793795932213804002293458328579822902986054956182845943138058801741189847802285909245725933792124551560634608394296068720098251334820078029524658783879865325782845428796819824841512661016529383371139763616183673421020391882954935049929525878360415375392024936831336462561518258595442497454469758224423312837645956239159078931512390128003641889494943809399974767416122489077666526277850482717069170254649923108050132057548976088896662570615476119892961256801405)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123029094814648457650498452908021746897635608642375806480768125815205010604032 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 7852
  rw [show get s8 7852 = 123029094814648457650498452908021746897635608642375806480768125815205010604032 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 88 = false := by
    have eq : assign z 88 = true ↔ Seen z 23 1 := cell (x:=23) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (123029094814648457650498452908021746897635608642375806480768125815205010604032 : Nat).testBit i → i=53 ∨ i=113 ∨ i=116 ∨ i=121 ∨ i=124 ∨ i=156 ∨ i=169 ∨ i=176 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123029094814648457650498452908021746897635608642375806480768125815205010604032 : Nat) < 2^k := lt_of_lt_of_le (show (123029094814648457650498452908021746897635608642375806480768125815205010604032 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123029094814648457650498452908021746897635608642375806480768125815205010604032 : Nat).testBit i.val → i.val=53 ∨ i.val=113 ∨ i.val=116 ∨ i.val=121 ∨ i.val=124 ∨ i.val=156 ∨ i.val=169 ∨ i.val=176 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
