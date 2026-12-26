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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 2348965891)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 7231862348606289805445)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112711552835717)) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)))))) (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 45631141994499)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301523) (leaf 118207768879251)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 88520954912905))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))) (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437539397651) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (.fork (leaf 15944730714125) (leaf 51129237069845)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51129505521685) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 52229017165851) (leaf 52229017165847))) (.fork (.fork (leaf 52228882915351) (leaf 52231030431771)) (.fork (leaf 52231030431767) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 54428711542787) (.fork (leaf 87650737709102135901454371) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29139809902627) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078370853)))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 125905424130211) (.fork (leaf 125905692565667) (leaf 95119098552453)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (leaf 1368103))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952419553286)))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 127004935774371)) (.fork (leaf 127005338443943) (leaf 8486322024707295297670))) (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 101716168335525) (.fork (leaf 101716168335497) (leaf 128105521160357)))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 58827831861283))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 62125695688721)) (.fork (leaf 62125695672337) (.fork (leaf 1466419) (leaf 63225610018867)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 31339638579221)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 105015911211163))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 33539064504365))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061)))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 106115691405487) (leaf 106115691405471)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223)))) (.fork (.fork (.fork (leaf 9371806279240076607646) (leaf 106115691389089)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140427)) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132506252353681)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 1744981) (leaf 48933972369429)) (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 123709890928845) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025212065)))))) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123709890961617)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 1859683))))) (.fork (.fork (.fork (leaf 63229100089443) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930430971941)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 130307766132933)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 108203214782563847118798886)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66528037642313)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 66527500509225)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 9150666052579048063176)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 130307900137643) (leaf 131407411962059)))))) (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438324327) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 140203907735787)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485287)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913489) (leaf 62129856913457)))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107241) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))) (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334)))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625)))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3375377) (leaf 3408145)))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490067) (leaf 3178773))) (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3408153)))))) (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3326235))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3326245) (.fork (leaf 3211559) (leaf 3227943)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183)))))) (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3227987) (leaf 3277139)) (.fork (leaf 3342675) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (.fork (leaf 3490135) (leaf 3178841)))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3539291)) (.fork (leaf 3178845) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3309923)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3359079)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539303) (leaf 3391851)) (.fork (leaf 3285391) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3424627) (leaf 3539315))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3506559) (leaf 3539327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10469212167)))) (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12214919222)))))) (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 1695755)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 17046683659)))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 85771570872336) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 9664323600))))) (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 139647641436176) (leaf 85772107743256))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 94568469331996)))) (.fork (.fork (.fork (leaf 95667980976156) (leaf 100066027552796)) (.fork (leaf 102265050841116) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 139648446742556)))))) (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 139650191573046) (leaf 12482895930)))))) (.fork (.fork (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 139652204838996)) (.fork (leaf 125359358771296) (.fork (leaf 139653010145376) (leaf 139653278580836)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.upC 31 1 [30, 27, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 33] (by decide)),⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 40 2 (by decide)),(m.bitC 40 3 (by decide))⟩,⟨(m.bitC 40 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 48 4 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 50 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 50 5 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 26 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,9395408898,5100507139,9395474436,9395867653,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,28589718409232,46181904453649,81366276542482,81367350284307,151736094461972,81369497767957,151742536912918,362875617185815,327692318838809,362876690927642,433245435105307,362878838411292,433247582588957,50583172648992,59379265671201,182524567982114,59379802542115,332092513292324,340888606314533,393665164447782,464033908625447,340889143185448,464034445496361,393666775060522,464035519238187,85771840229420,94567933251629,217713235562542,94568470122543,217714846175280,376077810765873,393671070552114,499224186818611,19596021812,23354118197,27649085494,55572729912,57720213561,53959954490,57720410171,62015377468,62015639613,57718050878,62013018175,195732667797569,230917039886402,178140479787075,230921334984772,195732665831493,230917037920326,459649822396487,477242008440904,477244156055627,512428528144460,459649820430413,512430675628110,398961164933269543421546576,55572861009,58794086482,55033827411,58794152020,63089512533,63086891094,34536232497912903700568,204530908565593,204529834561626,169343313154139,239718501879900,459650896138333,486040249208926,521224621297759,459650894303328,486039175204961,521223547293794,450852653797475,521227842523236,486039173369957,521223545458790,21745864808,25503961194,29798928492,21206896750,56109797488,59867893874,64162861172,55570829430,408630210234900743977504887,195736426352760,208931102888057,195736424386682,208930563919995,477245766996092,477245765030013,472846644777086,490439904563327,543216462696576,208932176760961,204533591281794,208931637792899,490441517404292,486042933760133,486042931925126,490440978436231,481642737930376,427975384820241810414702729,34536448719079703908490,244119770468491,230925091967116,244119233466509,512434434576526,525629111111823,512434432610448,525628574109841,508035312357522,543222907768979,525628572143764,244120844341397,239722258862230,244120305373335,525630184984728,521231601340569,521231599505562,525629647851675,525629646016668,516831405510813,33021464734,31947067551,31946543264,31945494689,33020809378,33020285091,33019236516,26577834149,26576785574,22281818279,3664450022650534889795930886312,66311590057,67385331882,65774129323,65773605036,65772556461,67385397422,66311000239,66310475952,66309427377,67384742066,67384217779,67383169204,60941766837,60940718262,56645750967,302267762492004626020765880,538822176313529,279308438048954,266113761120443,266113760596156,266113759547581,279307900653758,279307900129471,279307899080896,261711418069185,261707123101890,560817778692291,560817241297092,560817240772805,279309511921862,274910928015559,274910927491272,274910926442697,279308974526666,279308974002379,279308972953804,270508584964301,270504289997006,560818315169999,560818314645712,560818313597137,552017925607634,552013630640339,379611858025047785011482837,30506011840789780536677429768098006,275657520292919820109484247,33945864616760112255194,33946116849130403926237,374793864665728548109258977,295012731564574974149791971,2525699939344351588941450088677,27451673835331179581672,3367337155829698736959615799529,1851340786573205404646491160354512563736810,311907879299243541086212332,23909610725211147210989,2416152815,4026765553,6174249202,10469216499,36780085493,38390698231,40538181881,44833149179,3490025725,4026896639,7248122113,11543089411,37853958405,38390829319,41612054793,45907022091,120960507810060,129756600832269,116561923903758,116561923379471,129757137703184,120959970414865,120959969890578,129756063437075,411265404080404,411265403556117,391706724319651455163306262,394124871286943072905269528,33945864629959086248217,191337842970906,200133935993115,186939257491740,472847183614237,481643276636446,468448598135071,481643813507360,472846644646177,235323140444450,508035851194659,516831944216868,503637265715493,516831405248806,2525699939344351588937154498855,101210296617,110874169642,37635807919851809476910,93181881081063554290827707446968378520659747344689,2079965361398734984301899256115,111947714868,110337102133,111947911478,110876397880,295012141304800008190693689,114094936378,25475964284228668315065503156441405,473913975381508598435877182,494455678061052546466844992,23041778044314926414897535674814786,3644784427818549221701916823875,2535534551182010454857556201796,2416735834053376898483818205509,302263925118842132289786182,22068380863841420033864592079065415,2535592586705838546639310328136,2367220645020199975997378335049,295012731600610359648588107,2476152119350389026202514690380,2476152119350389026210031046989,2139382855178826834701491671374,2476177510334592010144664064335,113021456720,82956423505,2981099858849717077200128315730,116241895763,1911609144309427916660282003797,1911609144309427916662161314135,1911606725867492890238977347929,24989077512599129068293972283920730,2416744296976998214624686018908,2060165574030118826483497963870,696978715322273227600487835345310192374112,696978715322273208257674721511243397075297,696978715322273219138007043993107734237540,295010370147117758516138342,278084965896596592349352296,2387025266911683102403606090089,3268312835528038054057002471787,102823137645,116242747761,102286266738,113023684979,102284235124,110874038645,101210362230,112486945143,2476152119350389037211321176440,1709784646780773366659653855012440492937594,113021522299,1862087914189648425101212127612,478750269027835068952154493,484784271504135513069195647,3723878398533872666537954611584,3819501137640591746,3070237586602510439716137668995,101211738501,3773396000105323967912179667334,2535609512110016986025940717962,2198811231504886504404969623947,309522645611320900166029708,113022505357,102285087118,2535609513438380717716632736143,3783299521305122794240196153745,8600633083084024076584563507335574,309520579395827449621615001,470287788290532664729211291,105505984924,470277161668759962972721565,67797605706495997883648211980384342433,3070244840157428127491185906082,233350873089307347243700644,2535534551181866324278196867493,85080896402656397139494066357909393833,105505788330,3723877189608053071708579172780,102823268781,461828407236833154376339887,3763492480381354750471275680178,10304702164991478401066422056653235,111948763572,94768894389,84416120145519759251544258980620276154,3050424501049752422387882791355,37783526058004213338557,3773395998924588214412358717888,37192671763905632932290,111950074307,4129922732009881355041239863748,3793203041324257920268678074821,102284038598,3773381483992414502928971338183,25151356591633120091278263918105034,3783299521305122734857978089931,25475964356764217491936660864537039,3525797111177821447951515521488,4169529558678970041954773570002,83493556691,80427705397134307985614786269803123157,114095002070,102820975064,284125610047548079492993498,3723878399419406515654096589275,85080734083956028188793194526220095964,2357267556681259363553881133533,101211345374,2535609513438380752900200042976,297430878405763610013012449,3050428136091370625695795515874,3773381483992360453135567819235,2535609513438380695726400180709,24339961177118580650671964993720806,10304078169458791172989369094705639,309522645611292299977789929,1822452069906183584195434549738,24989077562165678076403718792057323,3733781915305984538622387294700,2535609513438380717717438042605,309522645593277903078920687,555392668548685884668290331002590109766129,23204007592449161808782309384983027,23203690671332491853376231406244343,101212262904,25151356598886822673028004585443833,3070237586602492414317411734011,24501695551654658545891650421953020,3793203039553154298817187156477,30506011840789780536692814877725182,30830530399284500837764638853992959]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 61491942551209698677201599175936403606285966736231674297933454419915836801298281647219614319001547183590732041151835885322627232716566373766870838974913220698917211954046778468311538255451656631156675807455150176991807522510424352131386840766653388718381734541794106205145312035478851140469254241310459601155814368316958848562052352964735355987868192174616504633075595832080724657718899697738071523504708780411160487036915451954299278098281038803774318354187887555507752583755136083412380852319821807514406662662329183113711544011721824485972015723972665569024484314654061133828068249469012905490058529562929394170504771975837904993820291449979885695130935346292708754764893903916575845502158953342916727366441289312498360262856835068930975215950897866449332967901030169741826550791113367663231008583536303490644911293321299913729071077714822424313645636025124364681441863655989741614509759093643845530440581584708882005304754339024014478300582442651451102671085858199748178407995603756563511653035581633020152942451881981479058367465950414206875131371345666057508571957983526831245911958503297220782042189811080384576624211912086966522256696129150012079499839014962686932355297178051874686180576705979916378633659779903825629232989737652395343436307103480308493807735629707718863419700914775870017772031220373378922991640422623837667787291338803388312007388904054582979576864777543551516585068384703381802308913836863316028785675423080776607935288413822700523560457953284985942844509360621197360409479357146328621112475448364844766062563158328860584090644187678590716456128426969107002954317004542425776884318621932151568921526655249239398063431973363356472079252842766899982685002230088129912705010340339531623485347709465562087550779597730880372064991145614613819546351163516261971487679998646772027279470230673069561790936474754226727187345652124252088865720335925279265981302456616862183867384373965687482636792456030022334006001318497824758268253406769314673501313231310672413310236330120974178647122307600740997746245320236666814275054823869527478331853971743919675349296398823183922011583239639784852169109252865382779985757052959563262842963816283981126062492850174965833057302632079480616529538817288229570976570541995975110916726149790606212830749470880664737880810338501773763866110291654328458642261396131130985749000467620000132066261480300039470866549399351657903239367400040216991273046384383342309591240642315603756189889484604044148604054771948613739511352401598573869743607435553371186213718113177004549891032070264508890362854526174282390346826430007726572951350430482384925196170407118595687329139137325390682873741202921815113755291524176256793018961559600985721829359191260633604499576007823235740615388643423771212259680521810892932329234714630462414257241916409451652560870899600480226391226270892854371433396380601980457762740878311522478325259655206364269120910835354622819461552355731109667532200665774625736439866859741852832853737287625414310547269050246487179867931716430502950853387598680065235756885903570205686668037619141651024797097736630083415378855075696431250974821500377129736850925118721203796160377591635690780915037800731866344639741253773380521489393256068549629863712487017499662397978241152259297436598732678087208859202600489002761684249173363149730917684261697909569135913425727696388758857263852787791520296511699379219933231261386536153270061700799442486039112721114328979968394765925931818756769227755144225624224317680042683638647932632166286459803377297383532327566096340889716811135077147585124525997772338931756622901655914077429375432473806348518715267300884483955121786807192214692757852049737214096792880571754033204124234303295626641351298939671206310311795486863935695718548473207759458834837531625438002650213028009753441297504598460387461243937827607297135605192936684544320287289531830206915875638213821343903050405612809508667815331785823679231789469985067770544707499157085644751967529643875614360455092251148411605581707783750494827778338162508309508989753760888712272828066100778883091377488460080902053794476411004878238741622188080081971547920794662364230825417322089391378534811763519136133832422164832670973665747846749442908163461950491644647891615399034569416363377357408576962569005629313428623501394688124156840193123674210786140205152274389445973038570403752865110194183557131224514628249625981137511718039060482)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [5397395638355251557166957296275062692178432513,25151356598886822673028006196384258,2357267558304590876233798455811,308312391481982579375968773,4120019211105230444888229417478,70456386216624323759461067773664432650,30506011840789780536712606355067403,23041728506159402222755218484400652,111946928653,115170382350,461828554846790351815905808,3367340786149004507199608328721,24989077512599129068282977166987795,59818018515166774244110451217749119512,3783298311641415349487571767833,23041411585044945912668983036088858,287752387290192786956325403,30992789678531565876414272769593885,30992789678531565930457468298039838,30830530399284500837729454481379871,30830520495764186554687255288386080,30506011840789780536677421177147938,479948568225676996370371108,70452816175774495827795735522111001129,479958604479581744309408316,400169500385016218778800701,70457359891139638563532955323616924224,115168023109,3060294170850303987673679401543,3763624253738522702411986768470,116242682464,696981374102832883206426034759960264086113,3080135061992547499192057729634,5397411943328352264340736648421506170493899364,3773381483992360453135567295088,3733781919438559667073520112242,25475914766627096899847914417197683,30830530399284500837764636974944886,461828407164757958756635259,691536856232048346561039060810368970953347,114097164932,115168154245,3119720129029576518541408604807,3729380746179875464,253228318989209752806616308309103350415,4129879201086446822857483096721,1911606724686883241928917029522,195868859424670205243167454,3723877189608053071699988222687,27585315141253940271372237661836001,101209379554,2535569612687524721683841454820,261155133526676654000935662,30830530399284500837703066202313539,30506011840789780536651033703387972,116242879301,30830530399284500837764638585557832,619653683963586089483164818126010537160502724630582089,3109858930269051490465220039499,3070244839271966393151471260495,28558900489821458297999871284515664,3763491271455481050854660674385,3763492480676610742045980365650,3080101211478870072072065389395,3060299007143878265344639767381,22068380834827200363113491885986646,3783299521305122734856098255704,28558900509164714133691705498047322,3783299521305122776637540635485,3783299521305122741453168022366,102283252575,3773352469772257303686535320416,3773352469772257303688145933153,460609887939227939716797282,115169989475,3773388737842498116878146016100,84567298917,379621450313938518376616806,696981374102783336583550534367036677165927,5709671416650001142840271284790201343992959849,28558900509164714133691707108660074,3733773447659456241663342318443,25475914764209097614608468057953133,421290750929032958071503528272751013581219667332397100429835015160,23041728506161468258095874416710649,30506011840789780536692826153063418,252570114579389769416841710826245985276,20690256627510603875408730819335167]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 580087385257490346491267914515016620509938832740316070141973990747420708239450295332445378211820972534246957560654158171946260581950309347564951500245042116869607107995857448690653229467131618906788339235397710631043856087427213506301405821834871230304222131915099925023866306829029009384546676886514444265830144583980580203772956569157868560103119076246421234743141351079124839633235530856423748652921536641464758604996837690886043736004965627528194711580711188192306448353937227700089213017500380932234995530262121075580110813161579956814504913512770825088995745124461236259697773189481007603532536959796220318820382835147376726629379179007182072978867527200862422836271284035448858958201754349944728826260985045276526972663115339167558966403433077416632446123490388476460871085715030659936222263655039797337471537672487360232386501806480798586249508939555166908300522331885769951218228665102634095499067366635626211613184385486264187040700217316295054941859390570336448955234584591895400786434798716025236443770183906229616671885191240878110304016316056791042402242527552272447721373870299696573586363876562762510798959216407403992516629916564994974205561898791750075985696280219532629191759651422103749301226816185739214205257007354063787259798286742750016176517646285389858099702454793392536796519205012246579972663448326603446411289632596710746194535530140730614485649186992676100391125682957599819870261762538939229234428984513535868550457923452589560666870165316062805826335133660427337272336931852807922207634779207504501484483604072506350080316323417188058100450988707019601278557254789965189788698947218078655346268214667318886547219896234186877416819585224363648510233201054331432315712087515257970308290573163285340002841773618554176626103471962787873865446729227681778589387509600123212249965981034288456952508749442237183027036837041127196250103019193052623116545474595830081090250496976304792784665666356075452336134891622967858072083232425425558023429966600923269403953045144030675487948586940917157875875707102516619734790874800028757508152296829977433364355092945301368510067419711675904489531605320766962590772945978319808960660873177653249136189078116355889739027610008970853327948001522235907467777632784866304311258383840797845053841456390897076649140536175750419745239242195239554175554761524169484194000088728095106406709692389588284544924114023128593553076200012070215038175890296674850238670004080127403390074472977978952762706893504805071047400308085943151194453927875820601002102436006213871422533206434896522392954663111098280337219669263442656602136568035840429422901441010929737261592619185839122896170440301280977460243262995540715089088881886173070977077656172463091561354358688585969830296745986769712560915467360933319291325134240320814999424061817687685910564467376419886283444516521260023107355651945522902262307289311141290267544576003120419079283242194332260894003238244597477128236715813243051599134620441737064826287328242685160596647927442582312478934032434382350909123094989319017483380811419799076915190316515109881400241622296596550595295283583383115467180837635174876239800847372002322550598)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [84566578226,85080734083956028483959120700346537051,3367345621852282965716307154032,3109780340941191465814249510039,3763604910925408868345191470232,22717170333585490824875045145941145,3763492480381300654490599134362,3723985993964926174641589589147,162184964378319173067663356096038966428,374776154674522877107836062,2476177510334501825987165656224,30506011840789485334737843195188386,114094019747,110873253028,109799773349,24339961177119318538449306784011431,2047364698541441415171450070722069500925098,116241765547,5397335743342004957008384139956039195459458220,571731539559820266956078559138598772413614,34831632655246777521328,3050424501049698372594478257331,2535573237251068067155528160436,111949288629,2416744296976998214634350711990,2416744296976998197031158060215,374784861591768861665694905,3723874771756413842441370375355,3733767407458171298338078069948,297428516934256594264888510,287123632921345234632269049637967238337,189424401348636873194902144500269454535,5575850607916304217499872909700801660329792719,30830530401702795198825277953578192,489630011036498777707058386,3723878398533908756912188167382,3783299521305122770042350179543,9317956058027188911068416241286539404453251273538647954655,32470161148251430589665,379620269776376397172643043,2228553227175809090343743526116,3793203041619459868643559347429,116241962214,23909826915584906826984,302267467254038449236808938,4576057476125529324,295011108088938300936131821,249913362567726635506149951232848696559,33649779844097590301937,26861378024972473799923,20284846164662158320711406885868790,23909718829193849738488,34684040540910610683130,33059484033738884519164,20122527447360128641001240997893376,2476113429001218344082526770433,23041728536384761322409794609124610,3793203041324257920268679124227,23909772878986988360964,32321614270791040505094,3783299521305050712447506158855,696981373615698460698393135481845781009673,3763492480381300700669818606859,23042055367062242498177918073967884,4090308651047825020622488966413,307094610216265481500693776,224887063195659512342091025,295009337021325854984934674,37486702611429177890068,27451565702741574980886,470287197922664710911759640,3723878398533872701722326570265,84416120135610189732794082226214835483,680637185043761743939122031412482794525980,30506011840789780536690616122512669,304684728561435151883965726,30507259758095331026126583596061985,3773396000105323967916474635554,252571493783271832245303238704474363173,270826835159379685299524903,304684728561435138729612584,374785156793719442012575018,28558900523671824005096054224491819,28272977364393025583354552654497965225673899811904723605665229911533196589,28272977364396239851821805722894856107057820047691903585438602550350353710,28272950384697290270106751276680842247023648110048560721638719721003717935,28272977364396239851809819582368655916419525189318162670560039509922846000,28272950384703317023460376766438387292171340675030859777511247422336701745,8544987157372205401893613549008630688886881129798844248683493248820616667541985292017759065642290,3451292827682004216495419611430368194599037457726369929632939832415539,3451287886748443473519492699465211561378989989333764101734156547560756,28272950384700303401551355331982512303481364069642864313430510937822631221,28272950358372029837865813164088189680508107217893646862479160010369307958,28272977364393025583366532949017616092700927612669930145933657464379184439,28272950368243851855597353815477223885137495764040218434366838810745673016,3451287888958449204924202504099998846580393785434880054453538383369531,30830530399284500837729461193282876,30108185147923100734781,32173968282603196323134,32174472685761461818687,27451601799733551109440,34535655966782998517057,33945288098829181195586,34535655962384952005955,31584104809011551475012,25385530408289024742725,30107896891158669956422,31584104822205691008327,340930363831959589640279369,340930363327552033328272714,336094069753274360757032267,336094070185619924984599884,319167042423459685991585101,355439244338615427194230094,355439244482743809678218575,423142632912737698656752976,423138205676134613663028561,285340291935918021595534674,308303831273901293110203731,272040779628476411782600020,253902021312832249476519253,3050424507100284478564616017238,3723878398533872701722058200407,379621450313938522672108888,374785746963422407639733593,9817835131486121562256441344726362,10385831797357913579243797868582235,1257819624170995367112986006876,3763491271455481050856539723101,3723878398533872686328894494046,3109856503562975099229216085343,67796956609947007405797159546214552928,85080734083975376461891013451033646439,493256788495342665231177064,493257378863210619048629609,493255017607924786206938474,483583611051007752809289067,4278468278593876283036271449452,488421675800973269150012781,4278463445251997265129083442542,4278468282136083506145896502639,4090272371908672979719595070833,4090301392622498481251604567411,4090296559280619463344416560501,4090301396164705704361229620599,115168220536,4248709354123799555275068380538,4248752881947676631531862562172,4129915476241102157048018441598,4129915477421837873158001595776,113023030657,475112864947218479671547267,475123491568991181428036997,479956833592163865285170568,484794307758040261008233866,484794898125908214825686412,489630601404366731524511118,109799380367,109799249296,109798790545,109799708050,3451287887552010587336224667137884247683895085381849906857984776639891,3451287887552010587336224667137884247683895075710443349940951378990484,3451287887552010587336224667137884247683895058785481875336142933104021,3451287887552010587336224667137884247683964411232975707768008302302614,3451287887552010587336224667137884247683895068456888432253176330753431,3451287887552010587336224667137884247683895070874740071482434680165784,3451287887552010587336224667137884247846283109184074769412781470553497,3451287887552010587336224667137884247683895061203333514565401282516378,3451287887552010587336224667137884247683895049113484932530145374934427,28272977364395034133280301569538747117856752607915803790511251855781827998,28272950374826070731458352473371986390375290615123008423432523800569877920,28272950374827276278303474405889787359578343427827773398586601138791552417,28272950374826070731458352473193547759021365228328398447481409336870573474,28272950374826070731458352473193547757026468509737553494131484692610553251,3451287887552010587336224667137884247683895049113484932530145105679780,30255578934535570724261,34682797512225863112102,421299789955531914891803479040752202464726050607646903052506142121,421299789955531914891803451810851932434712863251947471711181116844,421299789955531914891803479040752040086606977622887005084179928495,423138205676125801732085168,1267804147680352996499180033458,295011403236843491831715251,295012731564541987458782644,295012731564574964215748021,28272950307354357324133614389672711790977491725792077494175474189409392057,30506011840789485046472282671388093,3070237586602510439716138194366,285340734711818994744169919,28272950338619948396651722645535011188786525134587150989370603503556924865,249913037752058904137122888366035834307,2416735833167861145145346495940,2525695107773648276458404779461,15543241092695140244695662453356270043191435659410623021510836057459788034097597289926,2416739461273719756116578145735,3733781919733761615448401384904,28272950374823258320146717905673232473687902841686093846953831641070081481,34240327906621554660811,30831778316589461103425851427263950,15543218844325995041944325565321912542710842527425302119538261018186279140222105556431,3733894349982559728551325472210,696981374021673534230876377891761037252053,37192960029468036306391,249913038346299138246847887147439756762,167502525477800362327216208234809529821,1897365581583005747304426863998532375114385564170338331021130108985995670993933791,295011698492852656843920865,3773396000105287912726881637858,696981374102832883205835612903788915725797,302267467019816075650635239,3070244848421623515705372251625,2416739461273719753907621893612,696978715322273227600782983254887592302062,27156778182317086840304,127330048817201713993219551272356045300892437082151784047143501950784860040420597375342065,231612009497561448984585914188137702828513653050515240290040049358376453969395,63810651965122397204138449283530167799,1049896470536797712518548264443,2476164203885642158507327034876,2525624985795799388758018594303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 32868899669733107665161803616366469666976399915837545241745689052665321184698084938683363793596330838042260093469312691154857254890967962931490766105975996795815507432751886981313994131193769422249427667288663179847915717987450122282671619757599789197845827272543717529761664233263867743397990845246033330918838266153945219712862559995046299543546822183653205990736743698322967099650251303530951172717329072340063089825410068372546594986622281726507016341587281773141624872859155163756794747466092633364113679352664267519180019515531464731879710395475008278045281350334681722635689064403497688385025211197945155215137829822725522151545552774424591475002492161338175228920374801193829964882710762612774640939770456435698954559859657521678260216776740430198962094891821912139627422489425952564649342703234890985034787640700751784071028847796605909902769078524312798519655532492896144511963269233058325342407146750198222081630292154558220611187085819293168720829660508385438425231144029398598565599283970055494790781332748071859052625498790194500448952526892645001546342002316793764796173883543184217523449931934818409599771274433816013928589166951813337998997744115244938698408172371288895657688139680478498856067616430892312502009598158983519410908773518014117194737526670118771314919331688156638404513410063334697624911130270852341210018991397298936393085898222328924037522142312468507798767225810065361490725324892022003669516349747417114333327939469806377256631237939894735414675718147702328093090196082345124723873383103548741409363188008716260561961100110775026772427644327674850510048133511632009399328953370696859895253418127163259441679156726090691923247649565730317209085739056362282876174021487152174104411878519802678941670045243605540611133783676082020392414797550053019421261681758122359411656485560609126271238665727628881193483304524801450916832257919927794716078448968556046461048855503715994691590652190194928882584806955931743534262327968233040814529720112556779449002146621870750264068246298067136315278460449670014243997745410583630029574787673701552737191819608934451722568982449614203118913278341445922086058157771365098291915872266747703643387795753616555490822078970397214932432588131308271806916033508444677100842837595292246923635856609300659213966866740715245030060721396869369697346324227333079934552382892751323501254593906577693268031063130965254404213836296358988450266244580041478560591610241604706751155990246240060806862553529490868252006067777697437147417416410617858761738831466055515990087627003855318946971369648839643434651000536782486612257686164603559996740241002288554527845170307770208791264595938808994913725918055451106913979996120014522048193783319841572980380916571326292398708142299431193812263167939886708109650944135916847716619672283559097794621010500248587496476561659809994137849180431736055362320056002158197306465805605616130533615307732832750217713638190040256471466447316802499882983230234858777583776085852295535062269838047970422057963189056624711403587368293768509114987743480910345266823926596491633627996093342305016010038975640069266603522337596173658238925328680216382655912032175988464661673186411935116487601906295832475884955534516339767559184869407226386625407601091331339305244916849670610626783840155215226192410066355696586996382163929279242196620097861701183629798513449473941282284718069297101195027451403289478479068160955462605648765963678761149920440528944584931567059170693642930005811684047527252731320658759633546904371779334785246062936592793403575471142753959405027765874247831432977985130770572030509835428160647356739084533005567682752461776560899142987680222254688944625738620606443234046140401718332341765042873937212186568068564112)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [222468326869541567297984004,28272950307354357324133613658921893125526032623949661136033964361443055109,1862074615562820714622403909126,1897368297448137236899919519869355526046060071105439659473865976360009167609173514,308312391481982578569745931,30506011840789484830235728613774861,162184964348604980624268238839980660239,264782796933714012697237009,2812787166336308824630218069522,308303831273901288814614035,2416739461273719729718365951508,2238410805652363463629657445909,2476152119202652831874722731543,85080734133502650030879580561139996201,277154422952952319775224271699651991088,250569863037254002317148130494045099569,309522645611320888891643443,2535588953286669027320524412469,2535573237251068093547833759286,2535573237251068093545686013495,25070326071847426437302046837085752,3060335275214119078536250463801,3763624253738558737806075500090,14006153015856436930172827817199496164164572731,18600106526753745297329185781365058634396538428,28485214011174031922750,696982703330828668123036754277977304831552,28485213877015359723076,30830530401702795198790093580965445,291384330431810682260428359,220049884141641902740641352,27451565702741575243338,84416120135610193865603353880189965900,84416120135610191503717550895980779086,3842681951956134581177951196751,3773381483992360453131809199696,460619480228118677377422931,307092543226093552830649940,3109856503120181183861853427285,24989077562165678022353925388539479,2535592584787124932813792482905,5174273840196140618334971227265175119138002522,82955900507,3060299007143878265346250643036,277153449228916991009307096971806905952,82955769441,3451287888155004723675448693326575769330272676328792039082758508287587,32616654085183168976484,2228553227175809090344280790629,3109858921414632362678089487974,27599608148458812937832,19148892559436573398894741836928617,317309547632615659758158690172641915485339541842368110,3050424501049698372588841571952,22717170333585195676965467746670193,22392978635996709780170508754622077,4040787420632753455921579234943,1125473186273193690495435806302118689965776031868655235,9219876341950002712538610774481967670696676635023635519110,309518217924320449979717259,309518217924197287228905100,2069121502376488532258625379062502541661839,3451287887351413080950596811671101820029493563124925461366925797529233,231612009416666799241152768702768061515128889611890182755142841524216036759186,231612009416666799241471548729182783861769432753905863004352371414002524919443,295011108088942715088803484,15543218846138007566227916391876515561800653960340144330873502454621564995929087055521,85080896432399607344587011642351163044,30830530399284058115906867945707173,275661947511497510402856614,28272950386348620762518017256865298170110149281935293594462621372509755064,45677323562231731524274072920384882694458347558585,2535609509748491449034037270202,2228535091960079097015898347196,17039685887048791119097532441885587752400950975,696982703249649489134464017534816590239424,37045314008291889780418,3065353295918109414066250688472524280218154436816065992409,2357267558304590876233799243482,156867727846910454503139608633998448347,2238421686427551918456736683740,5397357526731373475494443725714463767805499101,295012731672674566862411486,29856974723800044570495395249559263,2436538037945628872629344212707,28272950386348620223061627939952897892913108845802043274920918264793700068,220047522958479643224250085,85080734133502651801316651674520295146,696981374102783328122250460749541778822898,295010370201160965587343091,696981374102783328121069797064632454518517,9219876341950091980864253169760998125520922311851398797047,15543218853375123409725588791649906202159468892958636663004313272379753807513179035384,1897365581803955981985327483395246677674403943887248958363159779503596734978365183,696978715322273204632077926352265197426439,2297893588806168727225953851144,309522645467177112707241737,276876482852898336196400906,231612009254854457266822831296223856919598106085777980480400248359853759534860,1897365579815916001865210099777287526443463634615300793572279561505484425838368525,231612008917846896203785972300301609059534875826069629240086055303255206565648,36455018197933184128786,34831632655242214119188,277154422952952319775224271699652515608,28272950348495185403007421231193725556758952433725015907207487695078725401,35126023839124121130780,297428959638095568348845855,231612340997087063444321602891377702934021049366164798099915233254247956649760,739375877179877342812707566016551699441079592416876324,24989077512599129068293971209983799,295010370201167567220512568,19797899952564673418709661704132410,28272950386348419453840911024141848469826477103950254806076169412830467900,309522645467170511610943293,276876482834883922386097990,696981374102832883206426034821534257518407,696981374102832883207163850541287111137097,13955308070362652726132898336479050,309522645683378491520423755,3109856503562993133419739551564,10225193418219527299371861103900852836386578946086748231520,3783299521305176813237878626145,28042438110221288937315,3549179592655148901,4159633292952622377651280942950,27156489905753658496873,15543241092694146285370416397849072206734106915929386100280531493649939281852436748141,227305653569584767202826095,231612009511033194795104893873560521999928278693116649334763948547468949100401,231612340997077190818614184829123254401677653591773741244745971228056114337655,168822178809387606603971444087015479161,14929656121781454110424799922886524,680641835962245996215470781043838336505727,80427705397134307838004756502717175681,3733781917667420008022474758020,3060342538067204693540858632070,696981373615926277933396179854709102352263,696981373615926269470915442552304879703945,83086567571750389445472678567690540938,15543218846138338917467238749188471844549130946673455378842114935731468001054385936267,696982703574168047623575859793126546118541,295009779833293012843763598,30830530399283615249898728347047823,67797605706495997293460516603259197329,696981374102832883207163850479713117706130,37192905966481298560919,46408252830419566654218266078323753369459834951596,1897368297448137212214136793549205866799632234321486304610475448121186047420438445,3783299521305176784648696469422,4090308651047897084812523444143,1897368297448015903975880393007091968012302569029420280744035020764233905865398195,9991724856215862088712853234684865988504786896,2337458099824385562577063778278,1043087759789181126661490264777812658339987360990314499445381703750767810521557262680140191732,231612340997072251492015919237508306195076702603092640160464632067822311872506,696981374102783355926363648201103472465915,85080734113695610434880810926968805373,3733781919438451563077391980543]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 182840244149735119713797497201835294805524319681966982536433666996600404105373638618712184045457104822937775277665691718002660340726602291918234584235986943688209806692736761741338480428347799231467264379956334014915427829419824361053079382705398957176327310751717111950272625901335507323808869003748952265407936310560340968048521144843441075442860079866989619214754246892200640179758253515791624576381842960642287122551385584649174964915004540061712461947890433379250069668026053210170656365452507742840630199970280719819366996310088200224457259068299243494040739621109812579433357002342206693732428252758072177647243838833998041567632941888015390688290940681189478080838166650469564233483826631433070301479450238046787211360795809455190311883381388480341146207048883422708784749724994572315476587265471519794959758668572154704064476868984790320656844802636979146095154138567796669807929392018397516958033093746660398656707805424855037111048884096397436772144781785728531189335945853414339300787030375788114357380523108122705917779761689435276813019819569321560012820098527284088105632009214233912169783496034719244659367635021896807954152027743422136546310968906475859010146367396443035172488536120048310286968878385112946445861294247697008017289191181259183864742354626693850684220278449265947391866723901159459457376534435233434102795985628033779973572279927715484466878805708295071115132317186906910791174343224872933711714030243267574987133349347325959252169132914039827809333719909804620854420408022181983632434330860495176152349842817215895302128726091613678039729506847203633419665032716145814914275761060184388492661649314588101456114615404720364924331910347136287586418810936780121980445349490388460332947322188972886242475347302838518900152371770812578608878671010970239758859713806151373201462913456798022721124349051054715812403903969888209622128742179067664987432055406767836924466587711036790317616073314005528787863119649827110218966852179298849773991608259861632729730769616848114313154307579603069676539978762711332639742527402090680234870906281206905336377742469034633417472623346153132452131118289430434534315511377751285397658215670978088396795646931283790384252648153830675274876073979560634485120877248813634744849820137869319304859900975502362113678819366897942854304437560353497608515863556404232970651438965934574593032629078368946068973998338232891547926986068005500542424464405334369871259263256452613415802634772743755331165949800243069181585704707286077999699431005176163071428281599138890067978658882743843247038975152533403192422244816686336682660093220934889709707577745474640359144606623529273157757762227070316558017720814142433519567852366253681363027093462767993478224074703923412052672139740484537758214805297906100230250832086051165035223610390920512423151460639324760320247164339913623652662425264649562125016276304509159861726745880475779681009090178931838306382867359467262742685819395304021864318747321759594255421429413962402237896029753924573787299611028114986796535530363251221072049442949312904193406442997520033994448864722838116830811468327054118895707325826212285109882056965886042736242475407778640670397288422990528940551165128347896612473267629489948340186251289207038121472348411946405211494564832890178048283844845936733089156952015917932066010644111444997844665119496063091858206853977203192950464620144502345855793103276334684861600316610745065795650877733983915904502201685551530129737750606389868680212701178808129162)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696981374021653717518250292483452142491650,231612009511041424528044323942736798346493615090434830855029965661414815864835,30587141469531504705757496295856193,2228553227175538874366101297227,85080734113695610434880810926969329768,2268172147088005049414071228524,15543218853375123504090341452490686554853468803508677669283821372723897350853322512493,276876482852898333780482158,309518217906306064357267575,461828554846816746537982073,30992789678531565876414268742539386,2357324384901914691888170342523,309518217960349246998616221,3060338901991577922423774582999,3050424501049752422387882268888,696981373615817302942164531988236096936154,31288488311733822855388,3109856503120091105275994413277,2693894148418124077380078541171,502931885031655350696647098,9367738265731277411833979673708073549715410738048250157502,2287990063768852693607158782401,28272950381403066887003079741564220825643419184794501292080557896570149364,10142403268035935472999816578243061,34536448719079704205814,280496766211043776005380599,84415389364675969903850071763343514105,309522645232919560387009019,691536856150938518815757369897866904705535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4237903137307030895361088389248280979113834860533172841901408063235236457107322815592938485556431274972305221819611875059102999055319952890523941132778194646918259132412262699572922457447265524935437059687482779985952015244651597682219005387733173921207515352264533987067829412806535095152133898732774782096524392203147625344792062100815294485223242103061562072678532252388792694060094729083915749025117125086267759913784878978185804883591547683023737108068723650863175649108279720377009204672534983735429638842961501416930165827105387410707474971340823394151569349211142454241792617915168096446161415052681073946149117292995675716817468447488649467030334766400819474259073354880659047017301666708518316371298204587035835893045647212682366580320193167345334986441006439238473802766357485274453734508646373003045592465822524372723622822533690060139344933012541523544634599130126172138893088591591242663217109866817608575323761005435144351701868479299454470550066977615888067822684692415309613586854677745968294364409269491468950694849368442572811590579352194631089989788921961965679227015661432524710138067675878492485046966842759036118094748962176499715382829839847159567697288839121486557333602505890436918635712329609959707811619001845467104308420797660920895385207156607561143799229362845825396347331839282290889907897309640300820393931826978728386349887405368150432692770940443945080226255445154022552436347754450333517596058875594426084003138101189613054207898462187003271788060303762858708071516160439624959119072791236831904400466702134661214773757200021018494056574478892048498193204012938227055578879046479288344181673998967839222791672670348551755009592690417326547310982141319761063927491389618979180813890178066617401434121249989720722978419915201530089593948930724079060278227093983648697350167697727525527956606433790888521618952405321918741022232310178604339873363866569631730922257963643379890099736524519625009113935655477017047864967882101282275897275377178355949617435862659722780696887327890677835167264141742701123203265907019879008621007318535305709198069864007440594513881134747714244419283342963445742085088651450310950401155100781063460995459351371325267770012390432581422355046032821310455278025738799424454315581436117058584419015649818665342968161867053579210990456731633368819721022476369726959117618906870552519211802990290290379937308055341315122387003557878373228976332371668041114419429191142745715613298191782276447762611484078525685713467155275146907938342253314675355107112279749635244741723654069052954406167856804373667258633037928936267115022980593544054025277479963128282630220284590903691980675511767468404157942202704710561403386862447817822874243534518159423551311566491823469435216301608322090177320052323055462281158727195815008133821041611040293832848708234076228762446029594801850574076857373073321128405386907664955227807033648972173499634392731572961318179040042453937798258720126167097920865665)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [84416120135610193422647313327778929152,3892234614885201898028365322754,2535573237251068093545686473219,2535573237251032038360120007172,4143813095423580677,273244834714925284021344774,30830530401702795198851664353597959,3050424501049698372593137064457,4050661917871631396599383661067,3050424501049698372587767831052,18243686561005654557808087485114705637470837265,80427868191265314913304215336900893206,85080734083981415483268999769270229529,1043089252608911784985562884297302693282376878210719242986112460083233288822050193390318557722,270824768565526694137338395,270822702530190434909461020,30830500685096632955806388292819485,15543218856089000716911345892067598395159667832826372944692880675523016889415694457378,3070244848864273304883368335907,28272950368245458891721327421169652782164046664262528388959925423331514916,1897365582245721687825138391926503134387573251584720348579557569485575259088919080,1897365581141334427615063612929753646395636684376909377212957453411657971161274921,222466703393909317098969643,31288920883831541242413,20365421138231644363140675460995631,231612009403175302554567810481197752308134439177224433493613720049364277828149,1897365581030475070965956343985372766875849615232146836876342780774574797176347191,28272977364396239851821792203781670673125044107468660799082497565903198776,23203690676168342795868127764093497,23203690676168195185877944975694394,1897368297448056347188296304403909345417887391499216459518169454182882527095200316,23909772878988867476029,2535609513438380730910772795966,67798741600669224645452894423341996611,3451287890966410619458889236121546457173171129014683430598100723079749,231612009066134830596890970339045145122363046540087156808713786407031167162950,27599554059083795339848,24989166711981803550128392893143627,24339485792427016597706669793253965,5709649634590590935466689920522365636157413967,308304569161698432016259665,2227012519653604516969650643044061765900882,20284568800803837126079475362962005,2822654423304230979103673424470,30506011840789780536712614946052695,30506011840789780536712617361971800,224883226723241147033623130,24989127097901136677734560738089563,295010812923025336249752156,85080896432393560500852723380489984663,3723874771756413877625742990152,421299789955531914891803462707198427990489783431462395517031062433,3050424501049698376993331092386,10304702158937846553160817755069349,308309291618259886177229737,696981374102783336583550101968689448754090,3070233959825051595825124318123,28272950307354357324133612562483422026797576859035089822279681345559632813,10304702164991035805212681543064500,3451287879315717446793653877256277102150258175527365913061015717551029,44214974365898902536844484252674918008472383724471,2476109802076023400422259137464,2535609513438380704522493205433,2416735833167915194939288624058,44214974365894249751705042562472903095274088569789,2535609513438380717724418382782,24989077542822864908519858592717759,3367345621852282959114673986496,297428369414349415783275458,23041778062448813709110373809429443,10304612959555172107361790160673732,302264220284781517201021894,2535609513438380704521687899079,391706724553847431879597000,238184952586128548187151305,31288416254140858670026,29856974740725743968868964479966156,302267762492004611255802829,285334240503053958726720463,287123389492809862122088621124454456272,3783451845220452324605416938452,17363565088512509717354553282829270,3351078359224916952,3070237586602492420919582202841,127330048817187237994092301555755085862747785523881732777694010373883233099762833276181467,85080896432393562272676988942349212639,3070166259093691409269766527968,374785747035484401603124193,30830500685096632955841576960924642,36158464879360094444516,36158356792969037356006,295010370201167567222086631,26861197825991664901097,231612009254854457266822831296223856919598106653705264886346709506143834250219,696981373615926269470767868599715203161070,284125314881608709078588399,550804898609266247932789832295062168526313796029455349,3723878398533872664338930375671,34805427028982903952681496392342520,67797524626382444011397843746247810042,3763492480381300654490330504188,231612230569129058343387283933053469271502995629715436625202156385811033660414,25151356629110853625134670737611775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18374408363070442764059539875126988228243731752689873450339505275521491273913317122488415811159931205427697498286100946896861736197233286285922919511826264916661731863945651577271008707284454296603877426117250483943650555508158997346034846068849787223861013134140861802364988870868230138198904541422278285149013679309543007332246391338449145880532324762126799506606936385678757911589327063605421811779581129398771774773096959966972496733826977780191368553890771921666956185483121312031268215006496147857279023417579139657570474191254713318088221364127747532121488858565273508970838174438768625164527581687307322510447629519437696242549800257311727075726880893420848172184050593514036540062902579670005453302186733213934212543030896711791760999083365249816136540823497788102928719539308110707960626647558246472728222600500547455165473496242973935324426141651836619000219400665512856262183190848882958122414758173849991587035479975448549703053494885065613827585485572498149618525619520008253544786670885651285245237712152919205648522789944861377118697773962717920201037400641217745391801840567886444780910474135313672362841643473606273686794382856369589527344097440458678873558517680838855390132876211409622024142824345516340301212260779070709560331277424249329436214446664088207154600924833792027274451392063110549393293797739950271121983853827646595032959845824600550545804648491710808356903003607349013644521467226867667967884315414381944821627819286685992167110224860990028627294134243350783424403201258606659539995995322694665120716632741625627608564927678005645271334253502467109656655316570574980390624454108740780530754533599549837475783870157835905923179965843950315763794405001147529086630351125123135334431596040677526739207627874786227743904624454957960468077599559294837231313566282698375113133698742719352469805822294755826180758625995008443503678286633016207356746782069610728817196334583096782579203100192601494678500359016244320414216142524384284053719627791464699720571730920618350414417524742544767480317754887344017335306813306872743245023155130076104675568028809618524863073998860670748481402856660992283150403376817961731890449603477988429141489706213272328940858320622633528798486929817683089284840938232114993692482534811850221478220042607386174441178631896212107409804420776654123956489940540192308355581990250735128400781069734711930553566545485051975487240185728456627204019393053859452838331782367438065482047404253066272302474907186305807642549867222648730730332150364137327825090932957729192420623039768413040096683797502311875471379253783195433976586255968745109090010515788439238192575066586873198666283383374836060585061746723814646502899116081204208777038389134136211680622168502939471847236197280172264873388156227896104167354343047513820882741323587625900593326072197320094531123061131678360071540032161187242974360525855589694894770003867188299665379287689092550755131993412763135735415948792769441264563467039855184033154254688714159645793123495480178186652138274722459841691330632577908045649967849318913635244149164757440958074650110321188447745227554769729546947276876435789932678252581852826617425655703031664834383073038334271345272889936948884246099120021026652361086223080)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3070196483124643542324197760000,85080409565408418080531311457469602820,1897365582687473900522556849558097159349586999096780744927425406669332332324494341,27585225986602111447124855753579527,307088411101201899805121545,1897365582687379535770297301921112150338121387074529221332461301044929438225701898,3050424501049698376993330568203,256319135028193776497269775,33060384775652712029204,2535609513438380711118757665813,226094366260204621716724759,3644650234838800546445638769689,18243947897864018181826231735253868529550826522,2297839181240643429182087470107,15543218844328314419690381746132190599209578619588993486386305498241316842182448684061,2268149173217337386396398394406,2047364698541441415172483304642159219186728,4090301392622498481252409875497,30506011840789780536712614140746794,3109856503120181183866148920363,10304702158946406833337084407159852,3367348039703832116370007170094,24339961177119318538453712347700271,2535609505025548419637296733294,30506011840789485334676270543051888,3723878398533872664346716019826,2535534551182010454859166817395,1154358762299282635668751826604507063295104,210378476467818964930501761,45677323578567941888480849762018636619844925201553,28272977364396239851809819582368655916419281800402918850514952142907415702,24989127097900103606012242358475927,3882326258719940343936451812505,2297888753102746234897924627610,3060255481682175350000681491611,680645826161727554313344410589044968660125,37635411574486292733088,309522645467177113512549537,28272950307354357324133612562483422020815645229810895360804070629272362146,308303831273890294772243619,276876482798848542256012452,3723878398533872659940615429285,379621155166037737070304422,1238086336430167889023612525735,3763491271455481086039033289896,2357271185082049720121322577065,3050424500459348501442420972714,309522645611327484350405803,309522645611279105838259372,3763492480381300689674702593198,2535573237251032038358509198512,233347625940143951204359345,3050435389646198234874783767730,3109852876490368361153159929011,231612340997087062037858495306299544287064481728697041741981216479025223605428,231612009497553220457193296312896322958301262681548926977622444862690154945717,2268179400643084937144448982198,10142403268035936211596754684386487,231612009403134163936273967771652038306286135295817096670886110640361369672890,3050435389646198234874783767739,3723869935610413561351290264764,33832327020624062058221593986768061,3783298311641415384663353433278,19797969280835568923860868998012095,83086567591561057885181871499740191936,7789386226204146541703005213367489,10304702164991478743359784409111746,20608176124192823071773857920720067,84415876746694950045558257716007771332,85080409585238430070539486083293158598,15543241092695471474597123253263403566097969094455443539497527291320695693073861745863,85080734133502647669245979159285243080,85080409565416877166995646704291880137,83086648750910034172654521025814076618,85080734083947566003203784101304638667,85080734083962073113039159651401112780,658863766751411233546042724385090626428109,59819560017913150879960194246011722960,1677034472543292600751073404657624922496210,2069142769780992561591647472052530403777747,2080039781052617337283866620197561972006100,1043087759910516441032454550543165983336190604736304648762179745975967715337647216515675233496,2476152119350389041610709867737,231612008917846896203785972301763422939967659320738680198209738235242799078619,276871612173775768615230685,1897365581030933431198719912946960869392942764816487808147787272150059055006260448,284125167091472341098667236,2228535088418015971499210841318,1897367392822345694091530387597200925395906039393578851465086915196126107402935528,147561671156635295549850407495329586410,279289906552890390252821740,461847149182795861154798831,20771415959560454458246103048953072,3070244840157428127491186433265,307100807313395377035975922,34536502762275232357620,3733781915305984529824146791669,28272950378120294065501210228044153177308795538383297686796263559364517111,3050430553942991833952122871033,4090296559280673508740310441210,374785747035486605189782780,461828554846755158048349438,28272950346847471183263741359581069026002864594896287545196290215887150337,2525695107773648283055474547970,2525695110135119790055116446979,10142403268033574289758377460145421,3783299521305050719057461845263,5709649634590590866092475711386795473160805649,28272950307354357324133614024297318791806104685323012339946149517050158355,1897365582245600333503714673300730005927671602679149258294747462511184019996712214,1101550599175946048341196394358428996023211274939145497,30911541116865416832086569659440410,23041778062448813961316353404706075,30830500677841897104142947675184413,631625224633317946574093167390768447167774,309522645611292308568743199,680641836935801660817971196135959457045795,30830530399283615339959725778705701,10385792183276066169276841876659496,379621450331966117467987241,27585225980556892053186375593860395,37272306354354142867972021413906551431710042627373,32322569069099636366638,3050483746679000834445918477615,307100807313386580942822704,231612009497493977271178589449688851222814240989795831146200353089570570149171,2535609513438380717723344641332,2535592584787088904016773520693,478753220615010639617563959,473913974660849086315437368,461842574390338157274930489,494463942418609938515959098,10304702158944044695246759694998844,3050424501049698372592063323454,3080149578991026780494838078783,154868611426354835881235007183481544002,2535534550886916610472092867908,83492838725,631625224389681438486269991882342474849610,296215310965552139463990606,272041074794409176534129999,3842681952546502449131768651088,85080409565408414686240325498412244307,1911609144309427916661892881749,2535534551182082512455889362262,1238086336429879658643165322584,30830500685095895032000235791359349,309522645521213707139390906,93544713900514753311858032038127017666475182104014,30506011840789484884316307806526927,3070273863084070169973710462416,3070322224545136182343050534353,30830500685096632955806379701870034,2535534551181866324278196870611,2535573237251068067155528162772,2535534551181866324276317560277,85080409565408413653186615379518856662,2535609505025620501427033480663,3763488853013546046423588838872,1143522737516025074686765096888192571986740062317190617,76740610311775209225770364081886170601430213737395414565133786,231612008917850187413767870246952312763016608027936597779008047204782676024795,28272950379764794286511827865246429777504733921453057505522395006002437596,275668145617477685215927773,285334240503053958723575262,696978715159825760915712521473993196084708,3723878398533872686337485446630,3050464403865959064571036704231,231605493601885784006491477360050006282449679389467392762943456079343561874920,15543218853375786193059389933926197712669702871599732571907493162499320042765690772971,10304583310648117730904779124874733,139579116047406914187329197901857014482057622167022,3109815400085126236027799543279,374793864827864733374979569,2773169452988929417928004312565,1897312203586648342581178182533529651465827798152399196192734143372646542632754680,25556985011725111680390381628726777,295010370147117773816503803,22828256795855903231646258583358889663627530646965693718655986309331432138220530441724,17039163288443426074002181167300440294481141246,2416744297419774144187285675519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 99653479048241509519038574109600156140924263834865817882754361961679883638727245381786554376820908126320751240902783978066980788678054831834025270816448435799261334243157381679011041500226267890298313376125302294188766179562942831160240409365799248780306806184465986398744085043496022739863789613280095809660528534283034169085930850869953562643085162712158924690945127587851636422030363116849569317584433117218449878316596111865695764326417709602336355155720706887608888043509189201743512634343755090532895326964432148878343080507979573117696041507227045211781648529019474897923906867167995119866252425653185181100588352794681084262897042899333982627330989797246160099946285701019711914886077498690975328942566094683184143074221860437843241692003352335783116758746462481408323868074823229720025922268022475020739395121656851072370448662094072836552140814119388019095252754407547024029909137096225506448536985601162680669635756865262463534304843292989885214913973441328881550333061482438424837361672712763793492071112353635385723395713208513357610352693394765842606758707868422342361646697273709078631239817694991497302463623445288338492218701428582869787450320498197029984645071301851774308121184694681611052540175362604697131652944255553355963043233676805091877280775477103183221112007925467596118509989080511877640444921625908292291143604808861493782313936997378208521607592036498091764395000986178115014526290707011249399938926310398747013715968227807984913963449777654579856499367015385710070632372110164735843002440231189708471563052351970149929309795777945727765672207203867617155927795427903558624540766984792318888492522227902305678156122722593100245578862166588572065347907415240326846716285966805911737602395854226098934007726873762007457963395137551538500880786985539111442437800160535914870234456759047547225775818254128996510916918864360816415985584288002058464179513165509062733057124014226648540306424035560083932513570620547733578901863871617564894808499314168779891982783435934116853404745211802670225398889685468791555225579473325968960336660126918797519730808717640612090847664073995736729514446680357374991299402767226754868312489784516259074444132162380483606074195650840880575039379945250601268759642612269193636928302048193522742189885856082314468770503472540942284013699384408036261506419528405301816013587744209276601659091762947447209406777209154795039104849111423258367587794093328656088956723823815886396037904182307676927236206241950066612132714806658669220943800479881276574191127966585632461134660885339499725607129469763980074822169456187492614921888737867407000958047483785703496134183850782002616611434604035582731410235361248722859673957644346875354105890016868466457741032745717442212651154818593612163822276406235650441902770523472654889152073513914240313074506063971928635948945938000895211818265747829970810199661720454794529558345448760840198962389595183236408481293834806755706940609103043081618455299297949540769887158755521731236395960891116333550759181012592564791587174535983247352439232492825229484362805767021945784594687177273333076758527604194641690579534962891688494596068804273973527221549091751586389884527031339216166173622350608394018996950063149043306721996724706782301386157563250816696619528211205593761198530719440714152660043397693299286638665226254989842045966093581790606553940531024231587573210757491262526973745885521301106564924113253252902449642451050202554444991417419645879462702813890375412642214206051223254916987834489799666675857313245997720012273437853196388063837832597859819463157046067976)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28042221911050895465986,30107896902154591837699,231605493601885784006491477360050006282447023611070837114673890512148002643460,231605493601885784006491477360050006282447022961974288124195805272536699248133,646734717777559272162172000800923378956259550412676807637732564486,659898754236128920499411754261382182996121437337745446544521436680,671417286137377362794496538539283636531000596219608931117529996809,651671231449522890288636908348595430471207765832005972757346688522,659898754236128920499411754261382182996121445160173872074089733643,666480772465413744668031630991611585016052388622708191527484169740,640152699548274447993552124070693976936328614772570913713906425357,646734717777559272162172000800923378956259558235105233167300861454,673062790694698568836651507721840987035983324262814085451310308879,653316736006844096330791877531152780976190493875211127091127000592,127326466636036695838105695611409816820187638621281315431871333027765377235922028889054738,25317301314020118603761819151476523262763114409483964676599062803291222695262583725587,231605493601885784006491477360050006282454336231306676156741686044961364188693,671417286137377362794496538539283636531000597252968899205760982550,45169180346472129288339321527630217390856837213490498019056109223483219479,28272154980698948242979916670017204044715082891803639689707117390302748184,646734717777559272162172000800923378956259558235159276356654505497,231605493601885784006491477360050006282449682391580965440549703367941282733594,673062790694698568836651507721840987035983331346706125112121433627,45169180346472129288339321527630217390856837213540064568010199957275614749,15542781571781823222425011671314674904807882911053695314499848770448621586143149956638,231605493601885784006491477360050006282449683365255480752549581908330588347937,370031225939494018283064471846848969621446692905080213639591605783727926615586,231605493601885784006491477360050006282447023529990723557997789123089914797603,187009079671651559273646150314876024124436731149211283935193452072420046807234408171642406,231605493601885784006491477360050006282451677207249158126358865519543381597735,127326466636036695838105695611409816820186176851996922545960232943446794899683296631987754,1897312203586648342581178182539517423897034418529592957686157537255379015552933420,295012731564438624505470509,56377825827973983313454,1897365581582614778708196963561963336628266207528479420501945011751647081832914479,3367337155829698736953710190129,1897312203586648342581178182533529651465806017421892109462015429988466282016742963,1897365583349839290969051421045703327731600881106483976492117323564662835532963384,187009079931030362956368801380598201507803325114493179974301593204565802981608657011220030,2337458099824385562577063779903,33102090922442304257551995165154881,631625224389681438486269991888940349922883,1897368297447409226183214057712311472149354335725959072401604446758012172367470148,3109849250008075445639590813272,1897312203586648342581178182533529651465827798152399196192734143372628946420112985,631625222361400860412625312357990850502234,5174273821584839267129660755574919706605919835,28272154980698948242979916669927979282525271466617319855254984691074408029,25069929847608789446143348895850079,152372072667166681475354252415759170083832819523172,231612009497493977271301207052986501886087336011347623397808436179177801916016,696978715322273219141696518921839793053297,5513730381370970675909849151257321365798775392363481943402531197754995,2515719046891646965199987908212,30506001937269466253635221984157301,1911606726310214734813867056760,8544974934160850930371333573492680318523694711428442604685177365466779442400708704969643387428475,127330048891318598784955998015614042129893137646667655450100786450299836980397148357697151,1897365580257479483416623181690624933770580538558367125649420074949185363974463106,1897365583349461846778795881078999223275242740556524702087384758133818324344807045,664292329748109851069134687919590429302406,696975391846447391848380771360476148309641,642511599809138600658772494793726065516170,3080108465919231488580385447563,31732093114755835895436,46773449806566120050758621974216879026560284434070,231605493601885784006491477360050006282445691705460226138107456399709577551512,4040782583748739252703300099738,85080409565408418080531313656492629660,231612009564964609072229457681604889747253548327021288483103375438311751065247,653316736006844096330791877531152780976190493875211151284409409185,204715878490201446454528990925586865827,483588923893469157392064164,3070215825937757376390993780390,370025925398299683130075721954346740865899210453320208940696782138045320339111,274490611761449387114373338842778410667,1263089631794017410182274432509425869668736581676140594574384717796866514360512253545595149996,274490611761449387114373297056504290991,1254941487888679465837200649755788357024524718137061002817750551769253109854173096219332779698,222465965398034567656087219,696981374102832883204802379007902411890357,2535609505025404289055789457079,309522645611279106643566276,231605493601885784006491477361146310943638685185042715847930066523301720825570,15543241092693925375567427372444638964202759419037738658681735718402022901662889975549,1897365581803969488290952801251765975460882660118566991299168633468147713370136342,28272990844368768830065152798942804197970959600115077929611082537180504014,231605493601885784006491477360050006282454335257473660997055769296402674556896,169492229344865407857129415720234131426,23071090407384119365511191321711820546030047079661244495048112367861381689347919716331,1851221156783989188807646457891859437592558,512264563699057606795100364034607422128242389648807134906757055448187835518966863881084797140410116346163556149633016,573443560740009478820128461449963197725977076423885712808625128610009152435587225509173976399458257870847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1005455531400819088830779637812451681046271377393725985194131208373716846762539703960556552978607255241169446447105020892066750888400011952536789220081056595081342091517768981896661998399200921593447145052734226653198433457409768675256824403888703485015871327296263203200788539478229926815916030567569812337805207189873432415925918538072554999698780921220461562215134802982571313095869011036550840501160890660826882165056550612381080743875756512549677150101850470924111625640282259809150269341809577357909483797486643358335766055745323256309538713473450464325514081396360804743564168281488838986716606506817903589173028691937321479975908611395979177611548021138928915769183278471810126385126708765778405806601454580204137021411951560009581545344885229654870043605889612021299216547651447507165294890267669663854233405086998157122832771558895163200495148348897812995438153058386791160736031859366014726522083837600913338736270216577013737351458483459459094999720320304675324619219585668488387498824315738620759414368291234745691000232490773589245046053007555676347115889195115750869761425856982245317386073907807778322581910872564736460871642222208487120815120590353496456570423770661843794785289143727347792620847265435929101884358807197286314173695025996803414386699510210687462355389509614095456262967066329236987630793155815011193273943003917838531341809680546092679906201590209313136502449040547016296995781633474600278274714448856855895214824374910744132973369835978901821150932124398479779319338130394463469011806238215344143181932075049668313538594501079747870008419586030651222006858632041322337780576030029587878456977092776103054371171605561020894222452528242657773729360529385577500326471561118920980855602363273942272911698193337838936530532775513224190027223454176568511322844881848446638957577396861646719659595940734736580291330243439680013323139866619855665913836610052510563312637632079822755279523486724783940655774459456545191970466987235536089814176432626759840106894574071419337916408452356335223782312705062647187535170494755977165910986674989940923709916861966293457447747523349039235574580196830757968901507872746850219204935708994853904959394970337916272815173108394456393735110986351385118814165317217542625564867048459023679214455927672790651424993979911729912741905154533510582803363910110509278514426846521376526876230152667324696033115322860429765889819154842249543282062921440607145494347655352686559378437291131300714916016894961399344761527425664164392355854919747326698910911571867518717619685345968487687749595676450413011123624682513049851822402971251135598927005359631501510165320529970114501924256965309985781168086171615535349907073512878264592854180085611866449634844704940689561826136073723655820747402003989614213723349992134371794924196258779686673864720708120286464885377484603787062791463101543737686643145064262159551522749732442110338673028851116015125485184753428475151344459656105584980129408937345618249239091140591441157177763301969410713643552493250364035814103776639896999561232576731229898205905674003045266441614832928865652907773339889394242020102038136496042721713183040173729754490799404040128527121895946046)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [120972405078106359506470646418944860188,1897365581803955981985327483395246677852837128064847479923238195690787379781214305,231612340996998196555568122278604011879468093706985319980263525773416936939622,3451292827681734476326312597527197778072626904310922598829477848588395,276870284008211258962714734,187506402908061345915801532563022844964537187210789318634127095348160874424551135904997500,31436620943808122167422,302264663042668083249225855,28272154980698948242979916669927979282526164090734467102288777930028032128,231605493601885784006491477360050006282454336231296758128727127646683269374081,33832257685093264982575562298794114,696981374021653712679743108925731592118412,696981374102832883207163850479713386209423,3763492480381300654490329718928,28272950368245458891781192355379414843465261937664705724907397343654617233,1822452069906183584194627412115,231612008917846895601184205703180344939724403029240612143436894604789599084693,85080734083947565560427889738916995224,631603954388920033909855359428586725712025,9456365392050980768257659380318082122763509955,85080734083975376462071210213492170950,37634835038960754892999,231605493601885784006491477360050006282435057881394897098952864574838891749577,671417286137377362794496538539283636550813682953427013894529523915,1897368297447409226183214057706324065316618959195808106747670314607960963683328204,229721881895335532666101966,28272154980698948242979916669927979282526164011473659015561828130416173285,30830500685096632955806379433435366,5575850607917277822644595558576420015917801704,696981374021653723562436668698828986786026,231612009497553220658550965386316478207220763237599653208389971048756758094059,30830530399284500837764649860341996,83313889902056693751072410308411657924723614556398,3090490883059096509248268939389224031099012989440826671951269573036610169296068861,2282725268539578729973437747968617185914601576413318097212013466997408176927875338,1897312203586648342581178182542510579250288103054668465748989472376184267115536665,355559865055426661431612473667014095533897898683953301814526305484981169725726,5298050808033765557552513030561164320409678304690383112649278248362271,696981374021653723562436668698828987310371,15543218807234795399525059731825225651244103512651957919404188049003031384933982183720,15542781571781823222425011671388246665218360189223840862118702724693853200537030140202,13827463931362977752884127466519889262379868459,127330048787562554448440521186657213023866109590166131128588979359479423625726084167409970,16771162297569020007568053566485104365118136627,4697654129618454833976695486245633617518184719549394472025283462233094775952385066366147958973618361701310784,1043058414682412612305761858453606536654598451649049562169776753179434027969101141631098364235,231612229773729992497343763999230826841411403190064095092127246687069378617706,2535534551181866324277928436076,213516955428461172492660632658393353447176279338727806972073828210092301787537,15542781571781823222425011671388252652990791357727275074928887713686604249777230258605,15543218846134031661510615079091000964045978154407010411579998301587764674469002125757,15543218846134031661510615079091000964045978154406345716412847302714688179121577173452,127330048787529987371094958727913479897464653040896784108854045103838725563366159158223331,70000434603587295913863945875658561388550496594419674059494083123897027212531375518969268297899352572,573443560272733796208639266489169119670487758811258083847140941875305243931675392325181201062602459750911]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 65921360329324911222482087494489376301767984256831880969862695219995776656623868146537681257551598260120251665801633803740230478580843862647337490993086318446967664291282954428111755485265170997650361718748062934240670180140995011316975624944406688386867818614842116494831453788793342767029013889080958393235992360339595746052357205329602338566155277973778431908627812088402178368074374897776362351431003215064215925661486501542113044741190002557953814346920628826860216807394150154723935012492269324623286509132187416022891997513268253288270646044445554939786001992705822645074959222969254339189066281148402819367840627276749635203406231459721339922256111262355452850478522016123287089106259883572055711633647485387795875668232852535429529245368476146477415677196105317256443064351788214945804672366942714281664309332537965061155802449677560495196352650592336774351512010344345335650242693438036503500458925842919549793287095189439162852545487934310152242061840447049114745514237444187852504284638643546179580805684091677279185923172947937116976378257334923870483423801144802893627787064291728991137890286532874821568023793502436663427140238120011118997474477689393235223056517608515571045029191000849160412724563486738560589142174103550418148193280254262352451515402364670168698511114403976743925637512740676148592840378775482154791296513647069030971035482958290061146637301290206399163270195882737119779223758889912190477945401899680826319310127219535859697173831743557853987425954583961057002903491499067537278933196098920676450567868269190357725547120793120823249601650920780717884931516898820731371538016132283719191016227430449899767239581623872865393629703790095170810570319461245037076092716722138993192363810400189466635420834892468063226606034982218974570940934337803259091451510458949569864522608715910589378157370974684615127401380397365184239338493697023215187197633830121613734119476546175634463107058432102638535142735926353116059961771572794933154171744043134510122699131618251545914733170555919337874194978600004345818342192411955617862721675610508060676821052728921245737327372418764245866608402748740096263620995709725903444736015655497687874528938440881893734912231563921360105532423249504047513220247780367542991859916420449101518184415002032724723184458026943012111336926563661381098762379474169554690181971605506228778404466049728962773165691728469937183776720091332253613875964371044529403576903472560294736609228107784570903459088312214163573187444627051238180208614244101816075433056315369928184897007092194197694798798505559839443838051105608257926940163816875309169399400905562757842096863211184118160199883275753392365668103359215276024391127557329917350621964182827231467609363229284186657102697015565588201547784825015785587760987394244629695016491384276937759786729793834291015069952309947125799836621583767049212368477279602872317844335496363136146080112316366537516937832622015037024816122598877561320871470277520929484168492972503178916696425609)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1897365577055001773701414685102033733110782071547152078446156262477580730621403705,46773717464511158395147109146126034684136721228479,7699964052499433534798835516146361020498071803157257200323,9220421119245622115292469123201756593450967826067097199301,15542781571781823222425011671388252652990791357704012043509810038219910673432989344466,3451287888757655446319700719306706967509368052320021207415698549809875,30830530399284500837716260341850837,10347442146729796891066723589908523843463874560873138331280557286582017271907928420681482057753305,28558900523671824005078462306886362,696981374102783328121069364666284957377245,15543218840708486104752132701402361457349308193837621767065663525265609604957422133983,15543218846138559611531412656953455052106961676254629605183759197470230579476787012321,9991681298741315433472659901677653093906162403,3090490883059096509248268939389224031099012989438960531811409033604885581305946852,2816295222260865606998514630161970143893706684066322878248258274234719619428033254,3120133657903849455276703111551448135509450105515230844534017941023407372161458930,231605493601885784006491477360050006282449017453064491517121786113707986789107,30830530399283615249898732911469300,187009079671651559273646150314876024124436731149211285929441202885427230590996165869904629,209169109764028547329696503,28272950378112057772360667657432721096534941527074685386124173571557860088,22828642208920856162033650842924315770234194960440383137974171691355864943470861034235,127330048772731217358143016558245848251394494820596446370836162202960017769606175715402493,2823705909456319994992361389929207091405078944771191000593006525963149760283222782,1897312203586648342581178182542511310179539960659094390698911110571089331946201855,162183666145628870042725544627421127425,3451269787403786228577770173740990378975914384266144590760617301549848,2535592584787088897419703755548,1897312203586648342581178182542510579294916824016451361818633216312917893266481960,3451269787402584497633235981650337543983869628606572546218426777903922,374793864665728548914570042,15543218846138338903928022430122439575256222739954610345658473808931353537963573814075,5787265939829796814661572977556392027990667109536821224266,3763488853013546011239216227147,139581167873859521300103170950451224159497728336727,2693927995832334076583849763672,1043089252608845088742714383814478457204141431101621271147868039299189434902763202598336635739,1897365581803470661805495004771850703395870011534116635485902906603915626425394051,2535573237251032055952574489481,170161792300233267696330889168935723914,1260185640645902907242815131148271986925610843676156871,1897365581803470661805495004771850703395870011534116635485908366894209038027629563,3181583098142708414703293462557098411057687293382693889461104354829311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 30682969190737927239135830670451198250280347197764982512218359363890707157489835863414001400270627557544509639990601067847477063171547616043195402991555688735966637446107781343042100646216856058746376022635810491868295307347992357691114548085494268856570887512495161313641863575582436957426536772934787380563186954068454524537057472245616037222170721998027105516679198050637181697051714969362177614551477068161100881658950056200294902980713255610539440799958414927496368285684546257667761595650072203919932730278229707766146336565460004977638466603350264219672211328997610146814896290366596121899888720468355299457586090926476847627440486787152214458811643161908362758498164453976926615334911844848660400581181460691049024138604259311435081874835041509699548253370607499115113512714056536965433639603249814459317717028306308050549174953880699827617596334531356707716441383962638916107920831809325253419439335949252337663980553811544368842030753109774117109024267986206624264995209786649768338581133051695711433159731846262727485922887213835495109330987319074804714578125866618884123148355538333104409108364958082668348173606377066350603593574541734457601299449476664297801488838952134879793470042587602357512779231916537222206602241162769712830508632153944618448375516988851746765514253876115104327478642106023135451670202307323003031973805845635896954755079586438752607015745738686779321690168927817842744359005011071864762372316135698979647953869085279639668119622356492584093501409447076933468060530755719225379147358264664471767675844745657586769999860660738653867810289287940640858138457155010300142085103018073272577051512402422192405155727409934406322444409208793484516144587505664398008648881883461062029233864391530965935978669549964899350249839276313936071492181220883985872907730147195854413923011580659452089714719092012940818361201763629931350453232587304342221770935345702997369387405738136266209278732138725838331959796229081854077051991324607774347742651736860845013432725531996113727762984875080863740692161110567546752416956789265955517099091463926971095732064086379807856722693874015604607502650692184971708649639972335935570457524098335693643107154676925676590256687770224432779036843695602478834058664077933560511834780746040551592190265791365650771125122039431765872840422432113699542661996492549825759647762446180452047064255022546060860496615569784565408866615142796141204938151010778410768395157007291321656483241901330676087686499192013077984080916590066536115549233010315125422026252449657831213577878857765457000626034966608140697491022765681587663852868977344492514956235995064164265223012756793240000378841953396038041384212864126489476640811756897339682417629200413615527156893444031132005862377010891411953796089698580245515128829346477732256426502120424759386061485727146790415752401925709109494682127968262567801920162049228303787740734059253589486262755706269972202355100137111102117781130072320344621478579453)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2535609509748077058486101320760,421299791009903814976821357867609197577400961594954828079085299079,153688422832195854249235539689039027837706169045788988860930116442048615324269192637785485,1897312203586648342581178182542510579294916824016451550007280442793689334944048526,15542781571781823222425011671388246665949334031675495285569164516510074396097703519640,377257187873424866851595329515286136608766234062373111793237263795086692656537,28272950378119289606590978553820351923620110537839208006839377550915577243,272037974534283957713118620,308307963849053923833488797,308310325320560923475387806,231612009497553220457193296312896322980082657234478450928960679255974021342623,3723877189608053071699182921120,10385831803406084920546853709981089,1897365581141172620209000573901655451336585472880569063362506426311382712930968994,10385831797356880561575670133466531,85080734143406167983673143150066443684,85080734083975374691201793541521974693,83086161616480270813841936512159458726,83086161735326141805473185555534194087,33507134947786305012361049418704296,83086648750910034172654459451820647849,85080734133502650473601444929386489258,83086648750910034172654459452089148843,83086648750910031811182987641114830252,83086567571750389445472678567690249645,231605493601885784006491477360050006282447023611070814143312430418513950451118,3451190793542352080441884359122067783511494630306843141541470136378800,5397411977226668240707327295822397570443060657,28272154980698948242979916670061805535777163863427212265285354116178191794,1897312203586648342581178182542510579250288109036113386489099158496025149698909619,2786699488393659199466998393911659639921166377006882707272237755292457377770710452,26861305925578472138166,1897365581582951804371819146845427874496497135332048223383932046738491359331263928,10142353727456214069707093567743417,85080409565427763254828386959087805883,225979145115233055274370905504377382332,28272154980698948242979916670061805535112144098500437524028465250696373694,46493614582774780024240957372657165515494181412322951203987296540178982336,309522645611285702908028353,421300192548255450493556469485604352646580675666723800076531705288,696981373615926239247622378233980198364618,4152253086933746783829213879870508728092766825374282712612884537058792,309519988901836724865345004,127330048772731217358143013266031382935259406879384906473520700361218721400967680224830958,28272950360011507641827401193728054637240075317734837048577873434797319663,37487819466751491220977,670523803402353696730974021978108711655235262402569715,28272977364386797840139758998927309585919212589413127961257010848820012543]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 79273163762446545124952896211718908546805838136392339406056449871160746394301080665436398306726700193172778698594977857376433440850658155768509254990007909475147423381566948174395835650186768288938305411920919840180885464242501524894518104418884704172972039234396415200071712182511709405404836490153755893877268692809943203913034229789263889234522022636842140964737878685132116541984464093843570627710383850882490569017287349026687321915680706231218369280007363103697991580234909219553508728963852504896385786646403202108574046276969133244056563830651581738347272623714442735829818544850764020436394802203680901445944050611195242072784278387039152044050952645096672694159831726777846859471687524915877627212152393857624677630792669413177365920621062304235019017237238071230458268924468146604141127783897446548835973552423481871853193834278809060118815705641958334940896433130841838569106165965126319947845705750479435083608234144694764266369090257610799533635819833652932685987799911447246352050349619302611928648280863884836050049395995984139209946834183069140872416965860584552194525083255639127013219194647735057293809224454449423620617112855193588926868876711400512131675201006865062953039238459607895594309171773659121367172658382860832812498073674397604822977684278734105642831281678092715397301777277805302148821785155120450602826713170482159349359454809164648606416108074030121672378071359767058848886600798858396532077012754487360306648736773365009962457556706330829973243885571267087755486757901153596352642596969138358528058637205370086491623842199348439575241631760110525894230756226805753088872694483067219869789653075226909403518351284524167075347661028491276798044996626244183205416041946827044345395257789987208444714001173446350402934712984940863666470937173900773172854022849131311818855981343150538725661265019402134536599776387418540321546198753660650531964542603736059914930801090299209740245445492801807178953050073100697767255818710022824489544856490357190760832681766276485982885450259501916037907380796397815854519188387396825295886287997440112461619041508472898313423692274310158445026448594049668600541951997549316336799815851314797343388685403780254013768067107334333953021970474865884132267751883507365368512671896381167463252504214597284030233939405548278311369632099283022555591913537403249631167103792469351640629944906540028620160766206916951008701846282048538506542977978085169173314348863544551478593098110825549218240054641104204881618919840471566149531825769749293481518332755315209610448917263206726529295655230506460486657040636295435334472257533517887334532452472889093554658985232660395017107474512761938465817682196071119181755278069373363196204076146801446462512393790742475460492011860056743740401424748487340836219617140625757771602910601138609733134656777879940048970674335458823757234776792090803868878083431180750031779851618076274287274322132973786998550424109913999223739014481624104222880154597630927872478368268959590039553534912469438445)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [34156786144698122583623128519910912,307094018911567440793740881,10347230292999390154753676453955876145268907197320028597817291238174132968415636685507874499667544,2268149173217337386396398954074,307090182457185464495023709,37487819466751490958942,28272990844368970482048200776324722648062320484569059436396083010156013156,37192960029470453769830,31288488529444641351272,2693928004244625903118235149929,3773396000990839734438347646570,15543218849757393764928358789854319076405666134350728952178846546306611037312621651568,286550102550648480237823601,10385831797360274762485232691193459,421299789955531914891803473596234412859327288545195927645256853119,34075715935867882517730288552814337,1897312203586648342581178182542510579250288105713124645507468444664569829353793282,231612009470575171432106829448904992876121931024101705697744470568821281433406,231612009511033194795104899860602202366093169811794088680296583349864872191809,2416724951802412765802888603598,1050916911656506794291489851123613862373330,421300193136733738186057791097869121818530743152100489056296282068,231612008917846896203785972302494352186376758435151890073723075358343028189142,3451287879315717458768467854997361279495854589288444112400881624459244,28272990844368970481973370065571732264624582820244873413890627971028002799,231612340997077190616962198789817663901480609644527539749405316973381000275959,148888302667234980382955102089391024121,573443560539777013369894165564843176445597626624989503942228305004432110784092892758127002522784261384191]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 20466838680725091171176297427928962123612058717507647517803576199845235478155141533632751764636271614852053504795173311221753787827954629181048449217683395845020896800052834578457930852699799890365002634428446357153045047551249598026964102088168972101441697244000664305200853010860776631787415679205433398204110883713086868006830953377397575714545576195278855092454222401735698804753632355506246235976988153274367839374823054035989921842602928618895074221606739106748529677780443955529113085189312510999616740992167570644626778993232899623135114323078627695330509354411609622662698461366753666874600218588179226399688285774431570100205038511569397248705758658080205862325221596741285091621984449136780411827882934647443502826254848060033017277633351857368051540129038221081539259712124062137822800331042309211159961519540447273051688760124443056884338140780026063741912758243612901644633475628287168390910477829473931128890232060557204855304672739387784917095532703799035775736133667819171767168843630936400194626973025836763204130492898696486220227620702257110548897053498541065195072768086413974014857859225789590673057175160897398968159038523401812110732039564906055752247941541838142922142706676525765958525951629178763666454042563795359205196968391078722759891671300281607033633098702106560416950010937929661985851354039633622939001756444604966081283596350129036740020841613917865510531699801885135513624898025801951074218149245076165192980568410364724966924318415948304353100900290010517921208376378265033036950526534989228410727629727121256616003778816209875754380267169874930085738252043394073874080336687764332906873423451974631832242807519099250274610987281082765145426103519561273853398489052380316441443800120193975479311847022645338384986787876747441909507073201011046874923680849155543192876563616189461866866748731529272264770675801987751898444395714118790106674897532916205762498427249060864592638768616336825356266779126388867598126036038392830429923625051610418127697044558333276635569100140523029092730631188462371380319340703321847449472611404877916101856392865158024298583308320821938033914947781034790940586489918617306666014106753370280931985234465383660252058672070252797477562628860186032465914840359867232467282255772476731658206637913187346222277917942303761864053852312905606451368333428038748849840948357458379733013510743162359464087824999530470958273539845658610618341563205072018459570581709466076235996602417058734457328678695058038234801869194240832894837324354217384375174802733251154403488739390726881741954115012256968141623584801089473442893095899448263830213483721676310632691900356741718093530801535343847128391344348908427201191849850994667784638161068676540661823049860384601563761385940239456517314119706500248717391568300883695688318018199768461903497749474522548214434888329909334807122539470736512941541612237359369611428708832809503973836080970)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428197016056141954565853710477833600992100652489737261197441,231612009470552132158690955935565326826225915009644394032664252252523463354499,696982703330828668123036808334367241250949,295011108070930515604154502,15543218850661246480002128924630356119796321793263084112095215288186261282465773168778,3723878398533872721526152505484,276868955662447781113243790,1911609144309572047243131267215,1897365577055001768764901013120453385746222309615782602449821406445680038317303954,308310325320560923475486867,180784176036588914836150370941794527381,25385530366486105663645,220049884628162604697004190,336095397918854265183119520,231612009551486280037492956406679221788669290339779851271696726335759452907682,224887063087562125901211812,2297893584083135722607916263590,696982703574227486887171208517129172658343,33797804220431612356776,25385530366486105467050,231612009605393007326736685777869016785825815459633708386001282236148254156971,1802636564730466494972551669932,210378477620868030871775405,379621155166037741365799086,270826834672990930912225455,253903155925727317498930467992174471348,3119760032585148303476044245173,27451854001304628013239,307090182313070274271422648,1897368297448056325788099644631713796821277178801897208233133108417274521834924221,2109692848188682590625582426304,24340010752750362258767647353645250,275661947511468910215604419,2297888753102674166295080216775,680641838234371110710808651176867321653465,1633459053337307130632313672755459929155806,2535609509748077049690008299743,307094019379952814336551137,51428197016056141954565851051210515898976054384848661298981090,272040779574323240392763619,2416739461273719729719708133604,3783299521305122776650426034407,2535534551182082530045391055080,270826244233001597423757545,28272950307354357324133612562483422020815888598910635481159882229248698602,188614861280543360269822187,37783526007417282210029,2535573241531181121590555879662,3060454968611312859006201899247,20690494345853826389068939088996593,421299789955531914891803451811516546521715242761807802744484309281,1897312203586648342581178182542510579250288098401072406287150210341808510997834028,130939343416618828491765163524010977581,231612009443633327122892016723562292784256684178714416339258261783090130757938,231612009605393007125795855491564383306374468220537282874501696669711792253240,270822407454404444525832505,38771696331092940330659250447037739182182825357885731279284545,25476925075622780022012931720259908,10421538441719040612388050029858603770456521618486660835658,28272990844369573378074893831401487512884945659166189150686450465656973643,3723878398533872699523302992204,1897368297448137212214136793549205866799632229004330932555568136460870439283632461,30506001937269170763430083478399310,275668147256834132020078927,1897365581030933431198117188562759354084295518099921851352278284566246455768688976,167502525319324692124102191981284436307,10347230293001879488322367771333515304319402669967995506682756572389874319465998796472629867620701,113745582663645807017988333006518059389688196338092375849204760368411142121557190367434355248546490781,231612009470586693379241829494097334342689728208101713615234485577051928930718,127330231031346827204344230628402720706928786898905819493910616633809365070148628276193699,276877220794718876200479140,309522645467177119419148709,30506011840789485172546683957717414,19797969280834093634738913020619175,24340010751541436493220407257999785,2971186667128732985183248460203,36454045257665012640172,1822467786679834455706182003121,3451287888155004714695982633565508239886833047194987691711900518361522,15542781571782044159199470717664122769717810925870379657989443935266114239572276029883,2535534550886718419096964737469,28272990844371782108632321567392234168130592069469681927093922553006533055,15543241092694477609628399323071260292475250170019881447815882037679109881541873248767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19874179821429325565604847699391767996799785940966653104649075701516215421977593092672702333507107188852446894673796498857876528234769098668282378131379829285045888803653321859655286761344146784868549521406825777986684941245449160796044531935364545806182868353125719703088352937214519030235055953260331511838487849684899338869807332112953135736156728838738490314057749004681502142447407843801440900391448401570521236484626492859266915102876911846678717885923073978849418806032073728777739802593665072459347558761047982785978743649402117540707955028830352778321822077227424903650235143112338649842317230044482453697429688180576698450547201548522747884063803348424799922799613469459902095613645127127565665771526190377100860075063080885608900299813675520726903639418392642975729015825938167177564080512289578263661551747857449370327615484031788565953281547691959058256904771817092008693276705941305848987408576705574602751458993947656022723000020024706624790232677719949082067326171508622521925892597067102987470687839986596514151162152412701310573243230352384599766024278680912323674776456013269380630595170537301912274918112553373478458058181351580323315832154945905969341471684651300921214221169253158741644506533924234695719682382112559564118849388330557875338558588332928677413564578146368586228726129571136363908402639562020471438603872001168427300084746816048041381055265695363111024890865490694370460961676187533499380210957342766385767198236401329436547525143475365816972149841281282164144236145282365674727702796367978871679058281897870107791906036205205615250371522154907224915376658750221518780458784049223769514451817546256530333613781439018924649843220626421297069897376588188016470779758291331115338819317289741979624111589465754715415967511534792478178243420271754854014092527442050779956472531942592437407104211049529410538770245299824781304965879283146121758910903721387321804667374986026305597398711113375128652684632372462394588097800180240904145112573741056264223614028850565672432612221706167948621115018194442914014168606578765944202554171765151907434290103097054554722821902756817227437716799868801601933137039635425815889104631311461343016003144341801679164970452157431398282131548735469222264856650437876776106359769280121532486118015396975412368905590829906776973324426099598336074043781222532172443836205675019019257348243919213680111208155406901739619038213973250591072219076969034906537928021860832123963999958929453927013739455818662111783080304501032266288587237466627905300313145395099351181700665468039548657837080169624163069277115773754452741127125833579523194416297487798080779074630126626165788134205263549073026104683602518548768351135201367837993662191187437449332895990292677836999628547511942798042865479013774197614253354810721034010095183963263947379057033173369657446780666907460512426020578157257811144715368485916412391094145343129369512783801102137239195695853665028719288454623362795443188824631481015804419398408167763622234793481407007687053463331346512330978019985781041428290127966904066932786092453660891605185104032327368368683766848261015443295215647543650598029737778107266463027320140439552608648948220933)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535534550886718419098844048072,9817617254039059761327089031883469,23204007592447390921342438517287660,5575817903587288124049691914674912242455751406,20771713103856247046943163496049485,309518217960358054099692410,1897368297448177653782052655550961672174928804759945439939242424101391197330385837,31584104822205691112366,3451292827681464757111120201088126044381820809398435605771376970312686,5442040692204085370789359897112202555161357295,10304662544857179716802379688750064,372747754002649781549269484823877116134114257947763648863166698948268962229247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2227761059880039860300546090672484935690107204076217304418587546864686315842802073821802273788759519754954350977975341700856953054943950238929364707137913637517796338657127505830349133293582917399099286108267971472193018584696216772794395107033045128396941614462494131279128977253248715638200154187218018706037193665651087373661308380854478821637237909728564113744101538347209306843699235977579359590467431562174613142067528192530497482836061322736245363120013742919080826592705370955490913861240868986917088221909847853113331962423268074660669521003666765351388285112355673383222070690802224703904466747410601860994242378393964033487050746333281991576642566676075749650002704846578833695131196308235678312677886154842638162631879408376365512900633558489537716108282531999458609468382217383784790828661746441382599140080646559903475829806046071623203684879962425095950763319984658527034262512444340698090820014868701827593244411894482823541170189796336779516167734610360396773867524294241740460380134563579105823606890600487019731251441583034104035210019187365261465723289197198211242684388335457763733456176796492178399514966884076884526372070416442875972306535248189130469003034109854502978924305919921659087565678272337311612493606489200160554785218650115561699333283011192272751680209044203798895412223420805765130882897194990716800780386382362555214277601648770462449599619728401877819885831382284268519315258312365329355451900520936453430434031746637520942864927390077308691565673713501754976677911362673747579223646109197925174266499188470648397028400132597789150208117248692366929942791578452423570538692271041276637658184815304353759424962130895754840781425667048838043545882862612336265681676399131512724042278407038688061503878596972997408311717514267270477736637388471684051938250239031152948195827574612307601115968836020730026042652300605513829731492775344806352336233579977005403011110445740283047836536769257423811149291908961624229251362520455750285863766399573393982230639750175454704518866419938090215755720646722162683898696220407315943358433765878462024642801942635235837228037674670365747196220272428573888677023645541466023735613087212614889003968794628626475491327907206584588984779402091341424902128873257669280529752626884668159817110442650036271034164121085781299782049211325775759910427056317917028382613632282979656846677773445643833150649201386014196934045693886306574788180927669952584436089648795925899217814558504095586830897365065375621191739737132260351075596549225920725995107909698316949702037629456230337997195532224598346809252207354799661921135674660861946453295842564975126529375158566100043018730769218552839609339702509956958506483572168970460169912448214356496911441055092716546573730635446237373709958078903459029742737704226777533962150346977064308458466474247564482063545233533213908849583858523513072271210503212820)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15543233682000655993458567874344578506624012230563548827325165930431243889191509732376,2228525421439308221874971388963,2535573241531253205581731507250,3773396000990821726650061564979,85080896432393559910628975008767978550,696981373615817339209939120385329359105080,85080409565393907576404943351246007353,10385831797356880561573465204632635,139946989407014489088177056827744772258033581042866,28272154980698948242979916669927979282525190416215530243610999480444464380,3080137487223749159026731199783,85080409565408418376039506800398019883,45059722963003497690772973446376917692316036968951325360596904063859862829,3451292827680680104426227579637481885417173815222458846210134117854555,51428197016056141954565853045863805960495930557517140696903132,811318243149102535327788639292548466683357,15543218844328756104491693161808830777372865885191647304743939480548511697517835628000,85080409565408413800796561580231372259,85080734083981415483359071761817644516,123630861337076076179410989513820515814,631603954388920033909707857540188693868008,2773053395667128232392851172842,19270005406217622384546416249007209552131206635,51428197016056141954565851051210515932826567719947241545969133,51428197016056141954565851051210515932826567719947241545969135,2535534550886718419096962051569,421299789955531914891803451811516546244411837520680246555307126269,4248798815520381161924362219007]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 501480804564461659980057691973361115986170775791017056465919915435764323023833535443843596148667285914257359855241209797217789853290869044879303958623064422177785319400947520366368648435889645533298807264961742987446460379725008241080929051949932316056629559851271078480436078775018938709761458358572804474180633485540386521777897781560076017700934851260565504078293202226875697580776182333096260267595362418645115216544235137679523385533021687164475123816990278069127858689955388054006617286566160508650004862250121849928858726719725695006605960989499738169692539637201660241810437700373770427134075035096220478002799723652785261732296510869134327665019009195423455894107311019341968237360225054986427727204836290045838815338911878783945345208793364416051417587703689983256434507926819591466952868979362956642234282372993200834142927577493822270808404422572870788372985214428158705947991472670916434831827935280659590714261935305040716060090729805247786872672346950270534204163540042714581064972089556320346162303042937896322233672067262798379695921780063357535751664476250420781685130218316362779443434397499264512133749786135874591465205462351363592806836656258193498366346693754539448321091557407982410689586505515822725197889176636231826352062949183744100358529773111799614921939834395354951188352226896489038466215463287272668421252581783715901139116277982768478872231807735831289933467276699576400921522296519926659197366112102920131835019584562980119990413915938690397836644108617193345790360416546124957548576963827052526694607791083344067429264006025385935835724125968236806037572055535408249721033071475924641693322917135847704315455215134627983258387411169008348774473836840580942751735614771631142683993966494591712847794478564508048175895416212976039787562534358969818520111810003708178658396389623386016596549653210907348702837757029412329840999807745819030308132397662342259156315445264639498816839362548936739518525558081050557636893074670482087967572112091801144546663479960591528292390644263840835295142138770202240418439214574960137711689095150649818618863321011248129372682398209349265730620857516300578332649407812102927843052846563012248591264802013032187535566254197081196871249585008126153200396344499862169138058294489221197180009947704619468384548981043538804713682862849984401377474769596657227034128113935683686725700172882115757564931105590614944677435378709493332347329037848091398127763963837933246558377975955469904850075131512972614155890877806848272887293675652243556608590797054321117597650406213917196660132105677745843742605318828965982405035638921675121914770466826914291963759938590832254498805997732254326270850338199156766527877838543568459890076951538069377481299094795373197261630707549870365866279276268766933946089020337164295102273311376615950626472428317030551895970954943973627127264773957307819591376062781747159241190895257932)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277856081061540765938214239619973140840582319709045894843,51428197016056141954565851051210515932826567719947241545969341,51428197016056141954565851051210515898976054384848660224945854,85080734083962073113039166248470884031,3763488852275622205091547623104,3050435389646270299072333754049,421299789955531914891803451809520189192323484574627368449175367419,2535609505025620501424885477205,421299789955531914891803451809520189192323484574627375046245134219,421299789955531914891803451809520189192323484574951671602811154346,15543233681995465192648153724025336563394131292513168458808168097607145941664918056883,1043089252608726478739350128850244292606932980261120614290013399176006980998526329616960630783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1569239012291117614049769090358730681956210792071978115959141498023534204595741800944731914410414060850096280912979141046202317415657249670565688896943763259944572456808865398947941153131597167097689580593102195796354514394259771563592914302636015397900522299660544853904319469483817973915255382329248565125476843970471362420064469177244496309907196825764992285487287184462706395330381785706874445874394449049977342794351013972550454796046446173802681660327893294544210642572861455930419115261228998017945223125153910471532280640323421053777938154524637754803972458746202684874059230832816508290210503385583985468411901564273804900816364131991668824098139223811732803132754333272331629330840275534996323005147856751841383536134165857404658647021844263191610155313684193501210716105183419834585930580755008174716997114392481639077353546115038693366112217579044414923407941181251042848444580606036865723456609074711846503467678939009654298917499318172021301533959166074282236899895918085443467377252742597204951441050404801142494878652135175161050974684028902066858375600910731628097281090715487006444826367711442769844111719082763999589883870911581495296744895823636868869323655462676276327670593261902424964491554895746181766382982166705285640185226578266692680828113129096157550596831730499237449880189612985607286114138288315997874386098246422299460846273581552963489664704127122002090341536660484900892357376356826804336876087503423253595363709398187051831653982425108512401415737804737364576848856217327363718210634672384177150914769086308886677496586610804852779839323913223113071446971253982482987723412622893392762394902155352732862465099563204298354681295647465639096042649804603683611820074371057080327268451837869870623947679199408533416827264423691284477792911034857321748318671055311829130220661761617855493592993645758415304171501204039839772027949134441589772860885241009017663054540933278605623664642384418089663348767074433983490586470607945832177147361556181308149654711692428837646636208456276770800946295184128470365108586248917096696192295482875709841954559034006281288218912493105262126922757597499907172910397653660850102598018810170141208776094843150243074298219928409399453952621274604177642542786761723618041509664125234184061037908768680234926822896105567724557434631568931522731690744029735854336545161861322573915135056631943210933188593683811227623223685952278790892108583540086478028836027662654242482630281588549068448119509721956154226644724695589948331207930610014391468793834120803491021219312259921881621536563875910695055693497334707690472728537946892733497523614946388796730030968721244118673374890713153784356870127374766380955290404700982701574713158666548840842105776593513919699580000906783658818928397229339850649108851043105452855835795429030127600782673101)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24989077542822274594695100035411992,2535573237251032038358509203481,473911613621687650901110810,3451287888154882076141693770158880277869756016878575577539546581446684,3451287887953132052290120563635120993347511823212661378946086844379165,28272950376466553264097281874636677150856477696501434954764874877402230814,3451287879315717446793653921895884442030008318478773110913821486493728,3451287887953132052290120563629673151757591781865683143468028723081249,28272950378112057772360667657298911177502817004315763171774373021370167330,421299789955531914891803451815504798446249453570140221045940301859,421299790838264314399841805728815549996694804623478580051516469284,3451287887752264796759573923880650179678152871848290904877600781774885,3451287888153999307822494348083310772111706503821783047688544304115750,3451287888155029267549345373577822914731879344230945958623672559611943,28272990844360131415474624301676623112216612513915666251996244141334212648,3451287879315717461761623208261940821757763326584159444858997581426729,3451287879315717461761623208240161420560049649518990476001570104684586,3451287879315717446793653877223602683766232977444861854371988595159084,421299789955531914891803451815504230310999584094858379941465436205,28272950307354357446751217322081808319480785860441954817485982311980085294,231612009605404528872382365065386494863294646057745354923930281154844913184816,167502525477800362327216208232658153521,5513730393222261369924296388747323992947988357894121231324790709694520,5351970713219357531156294298225206208906165491358877796438169048199225,231612009524453924340210892809024092641920400118571288337208423067649530277946,28272950378112057772375635626585277232552911115346879651796032192159035452,28272950381403066887018047710895215597666962949555750129647034818113187901,231612009524453924340210892809024092641920399307136254906741643518970776924222,231612009403175302554567810481197752308131780315505405949029445676236302331970,1154358761001168774312200271819134062735427,28272950376466553215054429584519516475306904781031344591227113972698591301,231612230569129058343387283933053469271500336118741460584624789956864012333126,3451287887953132052290120563629673151757591781865683143468028723081288,3451287889760937352083311768308105453560597694832790454720212386590793,1897365577055001765472686523266421210777137468410821592757849675442071357106565194,231612009497553220457193296312896322958295945525978791992028180897100331364427,28272950378112057772375635626585277232552911115346879651796032192159035468,1897365577055001765472686523266421210777137468410334814924943593308770614963744845,3031252380863666330856989395403704393461111331270315672255424099305692002377085006,5351970713219357531156294298225206208906165491358877796438172001546319,1897365583349839290969051421045703327731600878446973151050747573149647438785949776,28272950366593525871112226093232587177866052514457466531274980954541011025,28272950307354357324133612562617226495994918515061947981686893158364622931,231612009511033194795104899860602202366093169487146751780493383075650497556565,1897365577055001765472686523266421210777137468409036740698218857083844855091834966,3763492480381300654498920673376,128284782083488900634317000297932042341,3109777922941762106782305300582,1715311622122106150272030189987715408939125841853397134027363879386498823337711960283748937847,2228553227175538874366638567544,15543233682000655872077923600894990391509232095226425134726599082308956539842496999546,1897365577055001765473490163966973629302881045555739245113926649728298290029670523,15543218807234574462758831423217447971249201525192615895834617278435323581030690074748,43291204374949731792237583883892645790181243973046120799299052934568521854,43843344082692976895232364352874807826377332690819751723712054872472465535,42959920550303784730440715602503348568463590742381942244651251771826155648,44726767615082169060024013103246267084291074639257561202772857973118775425,44285055848887572977628188728060537455334203665038656463242456422795620483,45058051439728116121820881384635564306008727869921739757492725527065833604,43732916141144327874633408259078375419138114947265025538901520876096368773,44285055848887572977628188728060537455334203665038656463314522814000312454,44726767615082169060024013103246267084291074639257561202844924364323467399,1043087757056947273719155482779626158329638575262743855751828799612787699939828103492342984842,3090490889574412470359461848566644009498693948815470563442870179180514593518006412,28272950307354357324145587741836512525422588669594218052350597041963577485,231612008917846895199400654781124710619153540984455342417551639481198669639823,43401632316498380812836539977689078197420461716600846984253726304248967312,1897365577055001765473490163966973629302881045555739284732844200434735962206122129,231612008917846895199400654781124710608261846381315825820014080279361064972435,1897365577055001765473490163966973629302881045555739284747353376900015292059136148,1897365577055001765473490163966973629302881045555739245112719347564477504712487062,1897365577055001765473490163966973629302881045555739314457914319749133088444559511,15543218807234574462758831423217447971249201525192615896111953327330542356389364379801,1043087757056947273719155482779626158329638575262743833969769064639248269200914908944181375131,231612008917846895199400654781124710608261846381315819774794236035892406431903,15543218807234574462758831423217447972345506186376965417844625037289117785052297474208,15543218807234574462758831423217447971249201525192615895973264143212759498289444073633,15543218807234574462758831423217447972345595411139154336784344707334893462778016968867,231612008917846895199400654781124710624598058855190357832376039935889982140580,380875691457417653367663088467879408436171231528003011877900074687387604529319,15543218807234574462758831423217447971980130777044239688402648601623891524716007501995,1897365577055001765473490163966973629302881045555739274824484788456152901643022509,45058051439728116121820881384635564306008727869921739757474735320496517294,15543218807234574462758831423217447972345506186376965417814914476936618523010243408048,231612008917846895199400654781124710608261846381315824612268978390642014990514,369129250513021738856177564825951041739201386996208222652500952232159912571059,2416744296976998177245586829493,231612008917846895199400654781124710619153540984455342417551603441405996806327,15543218807234574462758831423217447971249201525192615896072342874326824736756064858296,15543218807234574462758831423217447971249201525192616220590901369047125797583583064249,15543218807234574462758831423217447971249201525192615895973287114574435813092981027005,3109834742898240070094595469503,2535573237251068093543807234241,1154341480712457417853775097777874092929219,24340010752750362258780838271791300,222465965397904807567208645,1897365577055001765472686523266421210777137468410497074204190658347420248342409414,231612009362694243935425396463760831530549921370192224516760985736777026646215,696982703574217583366856853408537700708553,380875691457417653367663088467879408452525388742139334578867838548913385418955,22828256849229371585069150895340314126677717066160781094120150169829715003948369326289,1897365577055001765473490163966973629302891937914794202480360940317144428242972885,51428197016056141954565851051210515932826567719947241545969878,10884026937243816481697589070641883358520160477,28272990844369773951055364494696225183226085333183305799771697657333592293,276877220668611490638082278,24989077512599129068282976093253866,1532004245303566558394229478175113021146903144876735829952314698634262083747887345060887310572,15543218807234574462758831423217447971249201525192615896111953327330542356389365461229,51428197016056141954565851051210515932826567719947241545969902,10304702158944044785323150825926895,1897365582356203537744973637983696531075954624719481246607716525608971088247402737,3451287886748443473519492699465211561378990005049799756724335818748146,3451287886748443473519492699465211561378989988124838282119527372861683,3451287886748443473519492699465211561379059340572332114551392742060276,28272950368243248935071684194019013110816686170885561178500970023047934199,28272950307354357446751217321903402352573113685201385287075989111928991998,51428197016056141954565851051210515932826567719947241545969920,276876482852898336198144257,280504588657459513487667458,379611415068972046080717059,2337507670063300966395765469444,83086567571750389445472678567689728261,84415876746694950045612314105944191239,2786699488394454526122407475077330711695873369311331461999206473170167315429110024,1897365577055001765473490163966973629436707298141719411359191691218006642497728788,77655945704702733827290136384390489167526551195917593890781142830671662937195099627986486996655812888,24043343836515657700347937542697112540743486783895353971507774070228582103552500609308,231612008917846895199400654781124710624598058855190357831342157559041605808441,3451287879315717446793653877256279096803686894794713171511653544145342,4248752881947676631532667875775,1393924860663872436581460835373153468297664,680645824214160630532299243144686900752834,3023906820202674084709806611054190933927537762272937769878853187167129486475833797,28272950307354357324133612562483422020814914973920181559795853959508963812,127330231031309732912207141540400292571668467599225477746178158160087814519804110106964479]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2373883586042372155846761091518897462701262640257613157271930631750214802734324525709595107594147901936709013981776822217330041248059615046339842926164627240081851328514603574298639531312201663382072921427269311206268342341273687125288970356032018205457656600757531871496639094118595380807990266601701159726296952788710090771948324504309074769816015500297769255610319990134351716855543070861960333580223516633593434058666663049790139889468693963133033605958565545535799827896676112548061603297995005517025912950154631570131366098047567933246737352894528625849561303845179796726181878775279371998694542700010188957350611484622690038023597309922783156541228090094259858164129595209268256895608408148165573940053884776349837777875869537506740484565178096021551517982030606114922470488036006834931995077310279883130797221616239395095903753255656613476797552673017447990928874096811869724547772691986886204061680774762274875792693000758295621727698309483622502932627359832936471855671119759826381331237753307122497373708080443150415582607600093980017468687445692712265130191502335366797453579860352341642329756707543101425779662729895611727106385885489838274158014637302961714512911575267135207872230668637173945176723559098441177393066566058220684875766441422696161983160216234320654457081369195308517709559870278834773685696072893679457310423481445785077612798219185273699097318447001091459581093686307219957338312842408375956149845710231176570355458663876888167326248943466828117504628320004277700376825953359409084223015304482236946944821014179196787252348120949150084772201351045250831893581757278120121767048125725612613888193738955298961756015949413383886270107728688301567985437848813144522875943833791929443202531861608759990592363094898996674868043730196884512426920777931892531611791798564516747533790489944747524626468047130677120940219554763507622220850113503494620011328195354592473872666051058430226753880643083987181195735306908361850727966237443726386889545556285325133924624477883287372324273917344497172849445789823674392387627918343678245367847791554275210873141598791948596565550540389776821226769004724772250399659183937692515397149143431435340466851362102217236531119974049576969347939277531965704813236797432293277298969573703376066084616821624415534262924086245574871269122795777213751691051514726062799046452190606968930035290576553989779980014716495751959218673806280064083352121665823744013286501231150742946738119304498140030963008522215466410539039318695367598603060264821362057500413144817332259116979678342634175838197400501366362871799748375318687967640900205220864748668334981573970650796589295811826083979192021611489843293255378920608676579751934132893207035576741728017555219512564740957162742128084288245785741387850634573292245196660943028777484497704037212626262799037938535865472234200868176460927831194537379321183879855727514897976148463324114626518525277876493426221150625793179307417999537299341519482954269144461420663140906259344345586468124631209988019421408670903246986400023934012910090676029934567593224171746878353292674393467514708940103746497727497459602127734451145152523320491539606741936868463065749277329561460138449860248798779455526953792229942931328080355436435799939274609072789354169878777164215244762441348220289839459705647064616516650914431647230361459281834739458969105378013303068716769899240411942195745589688818620772586895232162227680459096223028320862310882314299880740537388364528983996393282204879256624281930308447434010397852)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3451287879315717446795115691142156398087753346409192583351319020614225,1897365577055001765473490163966973629392105807744658165085791956431581931814695508,231612008917846895199400654781124710619153540984455342410320407706917814645335,1532004245303566558394229478175113021146903144511360420619588969132902002897010566275460936290,15543218807234574462758831423217447971249201525192616220650327327078932475450859631203,188998373054526158593508013127215136686145682809178509592794175665990063944880941862138470,4732873087291306438707206632560333126867436498762851758695,84764510560247522581500768622522758604924351846320534308986485892739600761888319170300125635136270954,1673892010455473677256553673325,188998373054526158593508013127215136686145682809178509592794244990628426661078248944972402,2270449032830585409643266331836701650072179,3783299521305122719464814522997,127330048468865633998920347018997333780473458894377882833062583747236744551219794140508815,20284737160649179937807856760140433,3451287886748443473519492699465214220403017800428210392289231496721072,270826244863569326593749681,2535573241531181121590287446706,84764510560247522581500768622522758604924351846320534309164897308151448425933023886423344652244988595,3451287887552010587336224667137886906707922871088853985505847056970457,1043087757056947273719155482779626158329638575262743833967107931072465247764219512169722720987,27452034149688306283230,231612009416666799241496107568856230381465119585273065284055677114580435907295,2436553755900015493228981957358,1897365577055001765473490163966974726811924034072323335601229411147948653022032816,1897365582355610369548740205855325253854680068139004470198159604308681617314690043,208891302510917624279723303053087970290163928841072418290412734741716443825382276883461116,1241451105997666436356666658189894281343997,939944327062833835451389315226635491937449827357176831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 34075981549011530260084669731950305620253225676755284436580780003343217942386634355865636160350544921028329589968115356057341307149547140453871471345487414588568219790172690942146215104999893752444677462238932466736741513428094456662713009231229462270709694066527968465578434964127179741757798460968334020333485670635051322362559997136832510741634910954522819063016670674589459488047632987796114994370253088959755908374191980101554338393017345343425851504206172304777945093310042983047912983115062931370686985141875627952521955433498174415136080601884222012294449268126093455008481060908343455711928600247200799884491220636279433537606316321551800892506590386522725338712306140676852450269127882633972251350528500631255539371028346062170989099913568934469064091114793878480883484720158218964270260396033410787875087923250009435780356311463389054350192512631086208638817341504509778959312454471516186755478598851271958961225957700450072766121989659506310983605253450101475891545520224099292705107209530755099985393605768970826960221193612815675103156095433402005802663979017984842274757153961170870812340086277822810666540527719732743076884973572636136049641957354797103401547776323088535214562484665107277404411405652789549381391394385237229221278149815009474642017776841676009875071814417454189114036682219851720662921663668830772882183777582762742128105444355232570039283489087576500895535995930321660598652434879221062778473951399271890112333919480543807356593019471791908537753033853184291623458675270627723658371509284619201246398902855578858563329947323162747464080020709824741325218684229842350532795565584075784147361305953595516448688638342597636384438094296660847325344205250555524566947388197147866816804742732471236168166271083322244599382510039130355249963324934897017025345895114561642319421205480034423709755719086632008418412290737036908065497161320421602492277219682043772300592233929875091304810603598257739699566833726914335571684171809996280437557258009135044495032425081832312314006947230478461369963737128101084543386030968661871683807393730377185178833205564039586987427842429052641103175713359539512391972131755749829799828759225882495228786536038069206870915368439467596834915081460595486232928031346665354528622724991296463508143240830856415584274513351448538445515164816048040265114972008994041782193271048015140882297505993952852550169997965202048486829010873374666878667462821238431871681732600674559592931935974036937231620951192391382569870706861379160524736410675492348011743174258327301984496450061372431274624707833504318124175595442732759844731697224360346299466950763786028830376012239216435851719058742023331293929504143721380261559878492882802544361782451596137360184675574330075808417628598199196890834035599438247106022610726873711986492112046751620542564114587328565652166531122708161021594597105429553711072028466860492241051371256)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451287879315717446795115691142154404245819081694197802702555105211450,84764510560247522581500768622522758604924351846320534308986485892739600791600089334170815236771230780,127330048468865633998866415604519096800758252676766346991745544236485726256495301580960830,77102120359165768407229123495031911490,3109815400085126236027799712835,114018989004220307069982985910220944366523595684378529256334599231058006532438649624229071858781008972,696982703574217583366856853408539311780941,189005658092568153390630323446687259552300015020058293408470431382874673253732906201166930,28272950307354357373191431360251506947991252111649042623928333100969014357,46493614679860553389607310603989185602114915617936930490584452947865416791,3451287879315717446795115691142154404245571493686340726647576891929692,32174923050122514117730,307090477190757295212934243,31141382964436661777509,43119472575099836357352784507198498557807127049323,255111390376796973930787951,217630704895485827718132848,231612340997075542099396050584845047247951294218792110483725790754983569142906,11419370055889275138156149958136634260629337216,143573987278232572819075323381236413570,20771713103856247263142333888902277,15543218807234574462758831423217447971249201525192612407091803186268314158305995437190,188613680544789860449137799,3451287887954014784689628601983587126960880842845459570338986429133960,28558900526093807769041019041920137,1897368297448177645549508015908141342731262559901235158477016091806890101632054412,1897365581803996448238423420913690137613762443519597862500551402380058937957987471,28272950368245458891781192355379414846124285965475800171197952418603775120,85080734143406167983456963770077590673,231612009416666798638379347637100620707333939373671602133812568870434905961618,28272950340265452953972930149503866250639813204085962620589217752207242388,1556422815968016235543091426291783912377111307878383347438338240787331936593921261245265753254,15416493386689754228425211498804391,84416120135610191503717535502817997992,205418781866110273451874527208593352827095840519077008416213792779709999426642678410458286,12683466113537460561494160535864495306611961311828298551985523703175349213659999302453720677790895,2693845784153945568554172953784,3050424504739119251528302048442,15543218807234574462758831423217447971249201525192616220650322490342384116435866531003,30586745259802043801457001245652157,37635519740046482912446,631625222361430574600788342190643834664127,25560134978921803091049644201810887589143601683577852295880496864505563674809947829453,187012236975533027147733090597547976214221575302335916742225915346120585934630228255716559,231612009470586693379364489002300815213420361312866275177989918272003824596176,231612009416625656806111333703264953286568481379541551472677731179460306842833,2047324821701567867691720659177774449833170,23042055352555132662802367977927891,2693815559385141724338364527830,1897365581030744678660351504256855739125245777956063533247703965788669030155597030,264786191116534402437985514,231612009686213604343114731577026272372467484080998006422177698775173363545324,28272950371537270886892614069848134741934335725067960992149719209488037103,13918333618681422390659830950827726889531713256777894109449270790388366738330692699922641107694832,28272950401149121574872520216844054217655901048233560709870362759221622001,2912746414534850537103178465445850542388398576993922818491408520326487775378322716,12683466113537460561494160535864495306611961311828298551985523702850771224369920170421464473679263,28272950307354357324145587741836512525422750978392276204955944441555367329,28272977364386797840139760460562751386017038381717478050524914780595828142,85080734083962072817891212690069271983,15543218853375123625429849518519388968145111580702599688564507337953247861960840230321,30830530399283615249854747881944504,377257188668751522260676495186357911315758538673763496514022130569908260353484,1897367392822129947051501799848357325774686383688901223037481901246047907922851313,2934978495668415246624504094567518620696226414049725806786984376041675930551629299,10385792183277394244725372342646260,25499426576039749057583411017222652623311026469857472935841398282277367362302067521013,2297888752659952308526050981366,2297896008576269410524477961720,12683677967271874126515216741846122876398099595477510717091052111700763722923983165115220923397631]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7432185060143340076491067928582516573178471229273477248955971956351866956276592478383174697666405026372353892255995347645126846789156465188680911881976645784491010490280651811496553963245538781491080137853146522128771768707581249895605978921889113978593605971073532352978326751994143132563053790919301781807628649995726873866514903281508732348811147629088416161860054835152594866440494725924759956870450832148816023155154133955759791607512449536404731405934273769885389931660719155549674780821086164113817342912615933928672214721449461471860623691467963023388135725401198664529254460172411154158410274271138861518988584243685648518274254098313315615056956443264172313747524954082884241218952544128058835341825820702919961494823332704025093897029721788229638961479283315872257103598240806426729317764267602277208480382146297170962132880611311609924289869760514636649610833318685485552949522867449741156459057201319714562767977392785433705857168438880561846266498838843440413155213122711798718945883694478598908727919077477487417777104239288323278947537971859958222423504067647531317754260211861129644791743743141845948835594864095778672093838168510299752800348820442208939020648183652921636546203386843419271272877675590912756087654194617117433270243638144691508403536436254411922241616983736942610120048569240534561025422227605766408841502162367346398911929298265819261090038113820215996001116042128444381792464462724561785350850088524882469622422492996599984489234490406260765923216287668495984048378659844022025975053536543132459829107140944159873028972801451864828382060494605134889424815357701151590478431318724155812630689903543901664673918454688634893855268481811704953912247044701755827127751090778472303177108736569604946060168261910562610137374858368940464362002463375801832716497934761440339421096612455110944605996289139532516600630020294505204057243967299399679273250629615300113961319170941811650518600881579388857731065542230389259456859833924428174486915737894004107182199601635757654636711481603132136062371816677892722704793569383234053577850726174724496662600978690844252264179763870071552115356188388654713622097893069750799253210920410643557039474598300717865434064441558952111258003724983158165824262627860633067839973862802119529898901136686374534700608374324206304609242503832373363138119070557823011504063542718385529879054697247002160448428362718749631799205804438349681547687096157487183628615619531532920795485302874338057369438540752122181017512229524765425940571615004649622946284623474189203898332701933262473613077090667410101722265945242411566114804287958537689506568836250550898746753150084753160125794376899923683493726460661925295385954343330495763243164635305201279310161235686344288455040760140089370667493867824783288937219077157425503809008270233870302809590830524316955997190979146346261394320548991716405868075468854696914551883389701288926659384281921819148245616160804449177472781218071578044832268329431763722741631997731680206694914740209591373993112721999077750881936433588903520723102226310635041968334695220056933159536524697898096005085)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [83086567591561058623177678062009890311,25151990540258574163035410297304586,224883521871146326923392524,84764510560247522581500768622522758604924351846320534309120290363930784500737533479936015803903817231,3763492480381408793662777603601,680641836205595296169107550082008091407890,25151356591633120091309050243626516,77103986350752824675209187641657505302,10142403268033574271748377534182936,3451287879315717446795115691142152410079039450777034875672822274602521,26566248156187234842138,28272950307354357324145587742104192274453903448449372998915496991826556446,3070196483124643542324197963297,25476509113260109674133707237570083,25560520338619802983975255342304066652678479258815498538457860633094819738793240999465,1897365577055001765473490163966973629302881045555739314457914319749141889638118954,2304957356188459400605956286267705242622110372843764976999189929270831922040682027,43401632316498380812836539977689078197420461716600846984307769499777414700,231612009551471471099078832149421180367039469865144073411588808488392274097716,231612009470586693379241829494097334364470458147033381377001242394645325592297,15543218839805406830179089656608779406950619578876500668220234379702830873852694410999,231612008917846895199302554112960408679935280862296289159245637985968883447546,1897365577055001765473490163966973629436707298141881700361094417502146190505719738,187012236975533027147733090597547976214221575302335916742225915360627695751991380916746175,231612008917846895199400654781124710608261846381315789547368974926680670648272,28272950384694076001660459795383565368887942077595036634415082711861377020,28272950368243248763417215647931533551650913609188553942070095373041055741,343786037873667149239728007237829914473572296796690142071335406565187983980543]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 62335683748723436912768466014200328163406587759571598764240608891232582174763656622702151118937788354030061596111878583335956389594688361784002280509051876272475091524469922304475423822416716573708595467029200888480211597111439504272211898747381941907729430375044662223899855659368068795587365291090998277871288150475176722210362422874225247770339301428167068373044686435856806131750834874973363286249034327963846829240442632971838619835757332587701982507888860267233896332726467022841522471935895571476146321583343989741102218503099777817778181061400858522212597954095748104948213206347413640753745249762472406268353410189901009234098386413364741292477673870714801162747573621799654187431658072379361853720832589571992047803242253165430095514957440424290931194247138995717067325260102133369590356158867032957986827100952227861692445400628544761841641349937147980066088743071884061906717274363168154908766756823546361796815002645912956024122542407833841957111419667591659225785986323571100181264353851564279614803458910191011831429222769680141642190339313710882604083342352355447348553099948367748473721022354249281656496506815377422205744239949449862178740351131765595346817605038704517062700127116902467327843962158870206900541592984600899844003052386522992096942940416237471897554347575275525697837327479334440334136023538176079150271167607971038536963226679452294523496206608242773218551586127185031906857185823360652114052224845698950211186103107491643204712227903088173523970462968534568212658253756915368585854218874401547856626644403836492749238339267125326623964587126541335575966229521660138144317109859212630783694454568613966570697188453105484611744013955393900930305493946147678835779979325184948549949451385297081044275779034729705564905647612510223510878380828842354628246814486795850173044118638891624550707768797781456102161039418554670764142263164636663247365885930563699769845992169012372549722978548079628175788921580758190448193097218989552976671610705511942725192235282192324058666895413343759468440312687289324465246428645644345858362781701752055085302799591096751542588786677766250917212754269012130964294023486858188525907265756572157441244013465510135686400938738098123353128271518345568203349576852209957476957179146176253024168546277964977672229416781063877436333715950057489548145588985485234983103787801771787545751663265620550915950607220265271699088134078870804476115597611220977014298012211505475506388241691009630487954618392633432511998736653904491497207652886192727596518235447620711758905561903256912316134004877609597585065091075921934413541499655077181564773480430107400107186650171528243365480570613072156438865639327084129425511187417443571063557759962749157805082506944133697113062973562933681558168947382764789334715731962068019013142847824944740970273310959165824895098249220044400626414145019052880237323461060789231995219392983031819508387918061544477325265519528)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [231612008917846895199400654781124710624598058855210168501110158379893237004422,421299789955531914891981895891376188919867405926676575471562340487,3451291182177250837640947746498181701964088695677831823218349228865677,3451291182177250825654807220297991063669230321936916944655308801357966,37192905966481296636047,42076497017914592565649066852131889312546205875747883095280437444633868434,421300394003989270559842255623195989397595093892805298128986749088,180784175798904427588505267738562017441,85080896432393558435339820069320177827,499305107032317927720138919,3451287879315717461761623208261939491475062435237771112922281848223913,15543218807234574462758831423217447972345506186376965417438545645407170264855770609881,421300193136733738186057812877934446722522949899993509807062169843,664311607935069014988935534273672971598069,28272950313937380036833633475024359329722205055027875163913727510880893181,206902009565278477711101774060500686929762104237883027420650482643760700776618535737800962,28272950307354357324145587741836561550676983041218529970286132001236203779,28272950364948021313805987289345523772094025945846578120045697496365021447,14006555826428095419675884380261888324557977864,15543218840710253315817330514151049460147955473516726701033797460153143670876273293578,5351970713219357531156294298225206208906165491358877796462363404744973,24989077542822864854470062235629838,1897365581583100118638101793954456065705515838255407380991942322494511286823827734,1897365581141388352444711209339951072681531050905645661353777044546092766443780376,8544974905810512066307321714930697489639099069831007641306370609978433579223124733556047787997467,3451287887953132052291947708323394111506024581760053285118655574980894,25680462072491843959072,3451287879315717446793653877223608001002823802449608743763178474092833,8544974905810512066307321714930697489036399208552397264709542709814586262635783406988826386544948,1897365577055001765473490163966973630551853451084526938231264176933708112464361823,231612008917846895199400654781124710608261846381315819771104815163560753543522,28272950307354357324145587741836512525422588669594210229994262095272393097,15543218836183148992678755338420451352394933645136796136219670539260178111405740702137,28272950307354357324145587741836512526752141233454021290340327592859974077,231612008917846895199400654781124710608261846381315775040554341517103010855394,231612008917846895199400654781124844581515750419509638671783435393617857264109,853412747204171803937232698476065982265188079343437026248933122571589951417851533431009760552330712234495]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 69357399232636165397101653882864771421474220172911087628351766238162905501674534649613161799959169981437860564540574994916222620537445278885890636050098046057388221230105002190069612586907758791842686916874502010358455848502446479309827657632797769278975964671739670085981040813299161656165921184092857845173839639742268120516461702077765774106020889272068332583833305715451377443655999699384742499970129081953560308184583388481430184891998594449648167389301822665392097825329427110258000544883680191061263596441402930772335122861440141501439566958943223234863606078274370705577269964149265229397100413532866244346813176558691681660569369655229962096095035379723244466869187598450551554894431015452945506381998465241203356629414418006175136311606694715675704208577637733138981375215541414796019001303408840270971325347234426004607988962142366618831253374468120484915488831329568244593909043847839030516746016545350524444338261676216316887664978920486614980217201374195956457658626011869136493954597440823403142709015938394451031753404635511451178369425990480193624637561103579919035497679087087089555603119591317184436702025367996167477633549540526061421779699126336300016891077935194339182501796187057588044194311380546546883502771192180652675016673127920116688651735888322044841113058736701870508429018305767052188313755466080856627483372053816793871646586637233386732042319014850030765783943344049449079802877065662805968765074829473279365227767811145105471272109703769669146031381203147007312594811435289799299795168635304188061920535743209797557514219884207484249405285606225672653630568252852853295358226761505222506462745279893371749090823288182391795502006645920434268466970430971232804510159617260086054324608222463400665877955952809271243938171459247265521299125002533883905429961247612847924332076112671852471076742320350528941502439848855452914940515712810260917078833168622214141334690068276981738512450010477824705227515513416587592956866883706603285430483099374075793514996175976071615173120381157542137458271194342405005937741699820910920021018766441114332550983448815956335423404085855999180431988278408696177370289997768440801171479318498292399014339864880479714421584653361142819813078596949473749393123248162408916403101598433441210750359031144450842258682533334035242216384755961049082940272663502995023470146047353542426187188989043272491788006118026654159219086830028216426807892633333981857502483674426284781133543238370400715908035581850863990803636457272877849533530809936941761620392579297877094987531688751699774671208601398361169089094509451084821584874916565152076659572016258106082616645667656834281817725545446988781815244410752498883960052399948636375333581759419298984924054407200991119120889171273984069294689222410065683339443442958343100613189017802676660946323973634329590453121072046699805764369731373682468278987261788638909827530365044428338966667006306265895871763620278467168998841321)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28272950307354357324145587741836512525422588669594210820344133247061899812,3451287889760937352081484623647050936503865189712603033850481235868200,28272950360011507641827402655363529113087541659190685753466677802101815861,231612009389654190602576042244738285445202196517894630124979000077835027593784,2535573237251032055952574298690,2104868625986377014914025624172692537851746951627469842585653405192724205890320968,30505982130228542485582658313894473,421299789955531914891981895894700151335374017537573699090894207565,3451287884337521452707392622104334980400244206866799647622810625030734,421299789955531914891981895891376026541770094197055629792810547791,28272950381403066887003081203378095815902803774892658752860670335884376656,231612009686254742559698571177491617101827799128510012163685201775036743727697,3451287879315717458768468033419656421109368650487498021433356813253202,28272950368245458818161541459607009363688225001389475206682497711630629460,3451287882931450669969279402211600055971167852410474244085253414763093,34236113167960512103123184192585188396565551300455529181439398246653672022,231612008917846896002918728743107177690971965241376349869051434963753826499159,34677824934155108185519008567770945256754110681867487758582331312256268888,3451287882529716152916028562119627626516317430740920785037632495860319,421299790396905598630465836304335711621299718040842565685777971809,28272950307354357324145587741836512525422588669594216280526318272005061218,28272950376466553264097281874636688039892706073145994799315978486369925731,297430878387744798961613412,2971192718694023007226758052453,28272950307354357324145587741836512525422588669594216871614784161803319910,28272950307354357324145587741836512525422588689404886048527139123636255335,3451287879315717446795115691142152407888499593456324436905304437602920,3451287879315717446795115691142152408050798490411867833282501367216745,83086161893844128102036888325104122474,277154422952952320513021970454779411051,358273742147023345535217784981386550377957325933804419773801803716023014570604,83086161646189622830547182709249882733,3451287879315717461761623208261939492042989711180646450877203270220398,2786652447415694773568011583903846939291697172840355848865277816031689769484434031,231612008917846895199400654781124710619153540984455342417699213431589322799728,23071090460757587718934083633693253990007884094789712554179724230912326310341036358257,2297546662477271164098847743227149216519495649307293245885248344384826843480144500,3451287890966140885277554474986355758913407602053551332340063922731637,3451287890163603635403047939319035195870617296999007220866618358413942,3451287890966778418388696826429211439411985738896853919846555524446839,3451287890163211316544586271771295459031666817848000823651339356256888,3451287879315791024542567268863663122335109923873703827762905991527033,3451287879315791024540740302592239963467924797570342956615726746221178,28272950383057008923446506692367928932790197384338707698294391219034962556,28272950383056204522652120381661782868102031826914936678540934692518673021,28272950360017534419644089770534386629046149357817259020135687483649866366,28272950360017534321564375155117499694111939620197471268536383663899327103,28272950381408892160037111478495017112428356543126680769729761980154821248,1897365583350176364356523758283069451257723164145194651447981777220880638834031233,231612009686300825726403629676129900744388453629577958363735851099644940171907,28272950307354960073049717911177874612316864321705686249047417638956481156,3451287888556641071215403809533559969266084444161263268189806314306182,34093708813911246158472,3451287879315717446793653877267166138459794155764575979226090348133001,28272950307354357324145587741836512527416755231346479227530817057399290507,231612008917846895199400654781124710608261846381315819774794236040296896313997,154209028426805252017822859479105682063,70525304783751166443634132035975651843360341801618,15543218840710253221424606083493982836405735358798221487053662475439568565784536595092,3451287879315717446795115691142152407888499593456324617071286208150166,3451287879315717446795115691142152408050798490411867833300093553326743,3451287879315717446795115691142152407888499593456324617080082301172376,3451287879315717446795115691142152408050798490411867833300094090394265,3451287879315717446795115691142152407888499593456325049416850434931354,3451287879315717446795115691142152407888499593456324472951692568803995,3451287879315717446795115691142152407888499593456324617080082838239900,3451287879315717446795115691142152407888499593456324545009287680604829,3451287879315717446795115691142152408050798490411867833370472498248350,3451287879315717446795115691142152408050798490411867833300095164136095,3451287879315717446795115691142152408050798490411867833374871618501280,34677824934155108185519008567770918025522422274674433920969812997827377825,3451287879315717446795115691142152407888499593456325229556432114727586,2119690013408753487928242710253804590056862061166266199994376240130977397394061987,2119690013408753487928242710253804590056862061166266199994376240130977397394324132,3451287879315717446795115691142152407888499593456324436878916158274213,3451287879315717446795115691142152407888499593456324436909699262560934,3451287879315717446795115691142152407888499593456325229556432114334375,3451287879315717446795115691142152407888499593456324436878916158536360,2119690013408753487928242710253804590056862061166266199955689285359420392803351209,3451287879315717446795115691142152407888499593456325229648806661503659,3451287879315717446795115691142152407888499593456325193549630696831660,3451287879315717446795115691142152407888499593456325049412444872227504,280462239071932515148785124905657863344663666700767835244176810293192783870641,1897365577055001765473490163966973629302881045555739245096999179496499458426944178,2608795798347177097397406550930502312829090812606405817038731795390482132446526131,2831116609682824192610662842147183095907369184493988273763860752854850553440287412,34236113167960512103123184192585188396565551300455529181439402651411069621,2831116609682824192610662842147183095907369184493988263856713661112999652169005750,2608795798347177097397406550930502312829090812606405817038731795426510929465883319,34677824934155108185519008567770918025522259975777478377681535392537295545,1897365577055001765473490163966973629436707298141719411339849173306120956220979898,231612008917846895199400654781124710624598058855190357825734347371633851153083,2831116609682824192610662842147183095907369184493988273763861048056840709226347196,2297546662477271164098847743227149216519484757612690106320296577531823272600844989,231612008917846895199400654781124710608261846381315819770957241210966781868735,231612008917846895199400654781124710624598058855190357831342319710624866417344,246086462579604269632412488731203640700724140003155792800127892339482230667969,25074467755865370823319778725105007862482866147562231434985337343284297191012520639170,231612008917846895199400654781124710624598058855190357831342193605435642919620,1897365577055001765473490163966973629436707298141719411339849173234063362182920901,231612008917846895199400654781124710624598058855190357825734383407027939883718,231612008917846895199400654781124710624598058855190357829571378236353221147335,231612008917846895199400654781124710619153540984455342415928289962919556201160,1897365577055001765473490163966973629436707298141719411354359972868620214802070217,231612008917846895199400654781124710624598058855190357831342319719420959570634,231612008917846895199400654781124710624599388407754217636352764204095901252299,28272950307354357324145587741836512526752141233454021291205029716968520396,1897365579153200064637918608485598533624313992323429852353405716285311686838762189,9479485559656095437901627976610167134707830956532909410495744974447224479638073685052541603297998,28272950307354357324145587741836512526752141233454021290322315393910880975,1897365577055001765473490163966973629302881045555738819225073631136268817615338192,2831116609682824192610662842147183095907369184493988273763860752854835162156546769,28272950307354357324145587741836512526752141233454021290250251195822947026,345595289267922875074543803973044811512130027404051301740026289851508947860179,15543218807234574462758831423217447971249201525192615084419395724743452708808365325012,189993019527345731877818777623508778366346595199997967216594023533609855541250153423452885,1897365577055001765473490163966973629436707298141719411354355987993591321327188694,1897365577055001765473490163966973629302881045555739076721437948603773075760003799,28272950307354357324145587741836512526752141233454021291006875730873072344,28272950307354357324145587741836512526752141233454021290322308789860874969,1043087757056947273719155482779626158329638575993628516997437432272780302256907012992074660570,231612008917846895199400654781124710624598058855190357831342193605429737175771,28272950307354357324145587741836512525422588669594216280634426659737352924,2297546662477271164098847743227149216519484757612690106350520608483923340610321117,18821502259013805376297760712516806381727619134364486822865649258862080322126322907870,1897365577055001765473490163966973629436707298141719411308416216480367463971470048,1897365577055001765473490163966973629302886493396923467416583032690032406302604001,2327189437322024110127281915389373320929921873687094090749457453340474008627919586,16514582949495752104580899698163877680089761012988741669598277422222276263053334166244,1043087757056947273719155482779626158329638575262743806727239100319163362138157154173440670437,1897365577055001765473490163966973629436707298141719411339848140180304856724290278,1897365577055001765473490163966973629302881045555739146046080001011082890790451943,280462239071932515148785124905657863344663666700767835244176828311990144973544,6972930183480326943001883176014900006460049112299216986628527846763241600971859607069564426772392309956197101,15543218858804423826577253941504620029792105478336486221691060384500891211387517975280,231612008917846896203785984276212025266272598168845283114418891688253907679986,285340587137866396477831923,1897365583350176352832166633058413851813245938220788069797529483043468313628424949,28272950379764794286511827865246451557570058855155824605878653389918059255,3451287879315717461761623386673345597590772680628133210289476598414072,28272950307354357324145587742104192269801605532519556088815779900148071161,1897365582135307173587248673600883662416348445879765436137474203326320918912482042,1897365580588763304771360310647367189458215802485650242890990693870340894692358912,1897365583350176342964361911340793781889795555115010150696469697861673867988876033,1897365577055001765473490163966973629302881045555739165848284631096793381871336197,26045802201978235358779509678516767315804158791850490277236188139715535366417418074887,170159682929634486741888947397396806507,1897365577055001765473490163966973629436718189836322550876999040526912012317277161,231612009605393007126237229175303045690869281471267044347899363552738393373679,28272950307354357324145587741836512525422588669594210672752166257801739248,187009080108887012024886484134627853325743858205989120052503813408181498925753813857647602,231612009686261325984072210500914372659687138596936010722496424714658605874164,1897365583349960663387208228367321343864687238100310792360099141171590906123041781,3120133664419165416387896020728868113909114728677400673298916248306360527262497783,231612008917846895199400654781124710608261846381315773831333355982890604280827,12549966923792403681344471679228898299449292279181007843083151273166569571025197285517380593400828,842228789304920423008104450754796972825395319959520489521692484460522625523172480655552983129731883777023]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 95338159235497348076849799640117952654889326705930977079362108482354462713046646428887899377149711588604933218973505855211336552338713845370581174450358143788157827520870014988455872257148990205544773165908945949997855844517762395475485455156600199788480245569436544333378959547488242615579668526382443320771753259289165020472928587159037676635266977368575369765535097352678725141483528699919284855911789056233782506624926984416724808618594966663453850113893194767141746393542243300098156139373758469232507825097257327972444886890828503941290089305249371791523583504525252057871232410788318177165720180820433875359148281436444966828516824545276788727297785805922637021054777277409084175042248569200301187360904537443624974664206765385502482214806774633233051715399858190736364335044938813728294940822804881353916887140102343111325822439107000275301699074712805108354539434612668164549005050731946613350588321926927551583197129494035584460529631317056888830696508034746957034625566761541653081609736707230344138105296346652377707443237850422499318333368967535080481112506439033191057534445818060850837111967017522217857470131931403176716807044906491887094812911731368723512034318804516506737266691192546010210832497045222878890618314447247086566246747970938409412140755744613224215865886209500727981226927748708318653098008212467699041174142903006652301365469117374397535525493315348316686754479377536561879774082086992455851911825950503614703981784465319717051550521258947551472335824380306036435555450211707821733538006476598006472181490278897599351444976053390233255734561564316958462486469301168714034351474483623550241246724303445600616237024946410287305304964592869331944155033028888510374448361802828503347330855944884680203509284387621430319087656348116448974978344760972538671865651737368959015270733695149600950702325322724511658536843953918715373817047030029198994699093186156498205024038425577832887108358246266174127237503148672878372876193976735838635127801386033127186270966837530114592774781794563304893650143310682624560817194687511649481210720895653863242922230192819995050641781420657047252766055194330677309642254653261177451117696930135451069110467055733868482964961741254154176617036130414943261505973198943318660832710095413349536499488236832355641979163086858516271878638391534132838790088541420624511812355315284410976062346332609534851807889514782304184492793267839768793163560194570500773385550999584449463403251753100153096603734769227624841064937878859224702720694930260231769607575368184769480917935658859616873874516931215497641761908444884842765126579716047001817873200551014617910340412055060673322220701077257133647525826856364237617200702222247784029810844503086925654882959221122985332175025833702859315522704239641464730298677639815852549925017492643319001598273867967616644654031731326420887781423119317261761562920824724485543153169814317783102106416225192718286436508149756726564439504025629773758097140561598116528190061079480847875820732250754017828716894422924537156632450086927076225620243348567214567679556726718920257169179447397518880848191212695942373749350538113690732838160881169629264404206180042453800720503639301807809259511753438647157646919918212283159213205864887329908529528482099153114245355707345264187147886789614467610339005888062100071886359373813976258925255602371948214480276282682904923977487964190864847177243079220052284319558827220424345350273122462899677543837579691522701378971682107612616051634514507297963767149139151194154564570720268652975456145686136052)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2816295222260447719596445756066071043702150625127233707797440966524278782006311968,1897365583350068503173876830926500011925035316623005340937789303461515320564038694,15543218807234574462758831423217447971249201536083646371853120404642976662070248782893,3120180705397925168942291911902351886313290925148376286432844315112957128792128558,1897365583350176342964361911334807105807878844036318306700455623542408254309710895,25074467755865370823319778725105007862482866147562231434985337343284297191012520737841,2228552018249719259737463864370,20771099040865620728869996007832627,231612009470534030604150567258319576002048499135506228094057132748778721655861,148888627185788638809681885246485347382,1897365577055001772055910225863533999644442339257355058127268617155097238551805030,15543218824423014929520411660775919747819517382825000015435186214448884866922637606150,1897365580478335363222510373747033641648438567391242807353392223284672041950559565,3451287879315717446795115691142152409835650535533214830585459017432411,1897365580478335363222510373747033641871516816718060534957972008546771511704206691,231612009349214270601948168255125700154778958002874751931190256371117630078308,231612008917846895199400654781124710608261846381315819771104869206751986728293,231612008917846895199400654781124710619153540984455342414157402527442976816486,1897365577055001765473490163981944157332285805217695716851101990312454449705663853,231612008917846896002918728743107177690971965241376349869051434959353364266351,1897365581030744678660351626862486780916769486998210269981882856311039694831238526,231612008917846896203785984275480962133717226946320572139870115465410175221149,3451287883132317919513149915447863411144342519026171955362941321002414,127330048617084032013832928805518452934590847080696405666585175482752945586875236111662521,1043087758271152390257319352774807166440168219285020331948873899425487996812904136869273026013,8544974923217128927130236420866306854020821212872807149330577176201144174348247855622415857106408,8544974923715666368656561226891684283175090523588255348914384506792167311660038654111910214778367]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 45195349772905134336958393926091971061111900961374704484379338561630084940415652451991466905497810842088457451576145811862006003487754667918893231458101153754858449049441682744028622247649294758183809508276458227618546966106562991022469830080705959568126634282192419250903780464110164245045239975504689170433053522492813756663158676589382550410807227663653072428830554321856756569555520698336591172999211712759805325299596101048684011895093112046518698644655777531502411275426578940207299841863616583933406704970577266985928713945671956038322510475907858232203563291412847783294823860134078457489822900778776557813485239699864827341123840207932948548682662560360411539649087409950740470273154871689396003179910697714531062337047096646146984609573058873741339904995196802943817716549581388131075662638050119523365398483835973956579921946377434139073116627190195857135555663120081160233771070158668363433127911739931106486380615828630710718001107373807662193076760575559599914403219896131397067854242441036621515527408950620839970753481174430889623419993928258926887038887233357589232991587208553305699525968393763573672167634496583967771034848525773914159978068055913269258126629139427981282961299221255381798991867040875976136217406854547867185794980151552304106729700594113410803523404534795318579001709712242832238877912779288110727760876494443505803214807507052594400578799978550546600760985860135093879625361847713410233778059925228576988291863237326227607301924962913444385628602177604761461700932181128171837033176146805358799342722329326871104940337497728048210638531276175662283355522206055084048483895645793622463758530185370413133019651820279459982872690525178071516952954273365643910440407231157810837538119917839205179181166893110585145342418445598136822841133443821178139199410160917532686663807714879900017794288933474730424827043481262967696361438002315087398219852930212790533403268667759439570911198732645268519439851283447176291040767830711010369791919362791783970464233895744462203179529379734350026078781266127568762927194382527056046003740100753074382329953303239298837699661656589107936958310924888629542280907968596924914397724116333055328464135692107498713935571142380720550425671507906896910145664448892241301703837841547354054823439136015343311891990956865435685012869272633010135650517675661553486288880741703459749439113873263917666997360768983586683749903401972660740100785311470339875018322444665513279441462595720889435665944409089308194690529515983094738792333667283763985137150433589524590854128680401106756032889242248452227554963913526097171120165434269497480325775015671557110665175617539443863710600293424520899758076980579808105168028296768782093790427710076917075285253477306818091469585877575408973643069559075712020096986021139139489689718061097086567564861320739241240425074983278326402205756460998703109379380886873152903887416313826320869072056709665937328824129160521)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3451287879315717446795115691142158391929747015319930815870540788940302,3451287879315717446795115691142152407888499593456324526994893197721391,5824013343697156593616496292463526343781683644252422371919025895817077,2816295222260447719596847539628968278868011232283677637517073077850552032739114872,231612008917846895199400654783317543052416740347843963987757505697294850998173,3451287886747928519095878035417278118911690974816201846838242569011194,28272950307354357324145587741836512543367653479662425244908179053144358909,75532365759656342255400882821509739265120623016694225282187263]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 323711230698923300749842371038025469565428799656075706122377822378470832494759505540680772100559227524990655375309195478825209430438489591477133547277765531818068785730529457063765447651053296118020021602705484780577059014276778902170866371342369741677519630175647136000348631338511651754701616455567035583366455551684160928687498453372720617362943672402583170663900154423888594331000746673049241808157967406518172914557627979051853745359157844196072227725966233466321595388184394643780174804158896062554878729772875185511930356580605131894496253911071636911364480758612604720672015080912703909861065217887965770719986477215671892357902510033106931689749882650247508034618958840977602969403178372928681466435959910858105886143179875317710373304483224130336390088764549684607121820135248857414729221158093446406705822038607348670782674012770300592476952014123394672701224882973139651170726643117427663239487126036172916171013994547114295379599572518427029817926563231394067616634564792694280845410056197079150616420944971771809074035059403252563747229503268798895847116355001949018971924994994937395150339797092629949433499337124734450662640240836000553660584334013461085191032214889368764734373298240902636469706511896417224232017651019119156014684471075568951648549451509620054150577239761638017661239030868059169167450852997559254919653179217155657408596712136912481229404845737436981261654775308828139661064314420047344083058091740669357248704771241233444625510183198625333982341024920310609071665678518171667097313116896904481603380129579208473415462060211656258190337939339060578097006326109243961406432868364482247585427948763158307634470928110364760693295145238510364269533398006527170786457465957585194166643744334028327898197625804269761527498463715893521288980437888895491746912404411383676765928156169688929882230330243559331039657873302894882380215442499610059655686730935044377220225408343395981066891700173048671085658715262273232978393587972314535972334433903705047367077391668239533735142625091534427800386459380438022429793907991836735592651635824017344709487814947328010277492398090565971987170347094947628105056780050397427009699372605988321603470077151689480541486234033549348223204007833341393842188807871115851844488064749860927398221996037980655086342059003908753254513434906740986498696115355762451937897764535096225086503662369986008326962319422362485242887123260181105552907382512754916018426239779065806466407798840687374110060675974001524786273027199191159545870282596901134551896357996020141313236328595422833222777050167455968348111924521294053959074982635645741926972465521111448239903916205383009865616848742599924505704291739829954535154754214790313063716174074462509510239627758983187310769301863935986457338330608023212946855509886673915927950394707875431238598635556829)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [380875691457417653367663088467879408436173225694564764140255252127749583454405,631635856185367139739608831080036301160831,51428197016056141954587633775802737591989332340006894691860974,421299790715664671130570718842871893268532595571844433788538634735,421299790421425527284320058038069264055673232317046522326065791472,421299790813744385745987605777806103006152383323443737609362915825,421299789955531914891981895891376026620976495456181015096779882994,421299789955531916353572757985797902967449809400687042598065062387,421299789955531914891981895894700151335352256282434746801320313332,421299789955531914891981895891376026541748332941916677503235670517,421299789955531914891981895891376026620976495456181015097854575094,421299790715664671130570718842871893268537431865508781258123690487,1897365577055001765473490163966973629302881045555739284740100264776260473337856504,1548274672062678291198017643538146399732905433572790350584170373883150784224843770803401441785,4179213033198304700088279320383934130440130773981387839531176543699450,28272950369891766329571407296853143917120142496402419202723850087520977404,25256592964511532923718478278869712759980591788723369515469128635103250873009515414015]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 6554060067074384746862592058276019281128989693779324926118526910128059583893714257637588878943140457132425516940937144836293197257536237941107396954558830227617956320428946110676245873975179942351005677786634814799528427892157589520731721982590398191669360374511822665635886624354734126380435007699347397833541915722814281599904028262243044599749766502835928345012053597696926303375112287098023211092421005446352279030309025752499211248072570055447801771151000899523670876917726759541008028423809293742126138025917293665249482171987634770228142165714987873223449657620940803724330573938436838797641366893572097680181637426357710207084141302369039330364949852293554951912087015072455020147753195654809487219809448931501026894595669004565864704153645891248420617950657665311846557493580885428009302147132219570187615386785002837640410664190788964456985631768921846448128233038329026381104125853178451117151654334234603622329828002811387426728050161762553801578713656560711892789867124447814156813908531351557912919411068993765028483662201778445778660640485770660725998380919119150795787723075712611903937193793259638800492053999466301699711569040821295006892728187875977695228987912314632289624374416106846678390323892417354076156793279462246979429958980493224631433770271941004831281320088123559707492360397091154861708256699762190711496373877067677694333240931815400927865706964970050398172162895524008863581033990869194436611241281595192751335846284559194889918066060967339017944206603938569989543225490265081393608800656367679951176604685173370517541243185465054017764871227729136963066295665866410888801880804580888294454968745298373245864288034929544277871982220290770937176030059885261865584917551478997740003561198562781494970575035748006046907079609066138593366255398564945386403102846046210413502305351692163260255524916777548186180077318486286361186810568486422037348166178738946626419760352555376056105474428665456002141731840648217043111905980022955061336198153640581287718461930056383918850741902203076512639750305756031039273446012310971944413742741025446049002720995056534570773188119430571432676777897052645476614441157581406005429619532529283956500537578026263104608450950265705482138998464754669670239927525097269518698527421417282221222834552254466190385600074945158701713335443736626781009775717382410407924789136290567826921602391927806064295187372459659681896224450737731771845445948822725220878445332656538492184697519083220916288360666508015112894475990592596764291139635326744253910733357329794061333028901443621763653276628626674628016244915815270202817386657462428725109302424562820146728125811160487783968124974313870689537076435536717916761319377479856875754349996684098544424070215503298871469469663321497330449208135626530003396974896677655061121335377906376769094610729617658331864665541584708463327335330060923783756107304433947277338919505)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6277856081061540765940873263647795116209635295410997871536]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 433 s25 16896 (Replay.Compact.unpack 433 16896 165865985394481466227124101432597178881093945565581529880074972843243222865856632924282732298998118965492801491818216610004545625586863918816475448778883566215469875249866028560546771982613543251181052321173990482001290871706838579999721591164431301149707622200829052102172007648439330476435428919726262091975130410374075381649348141884213908975292282347861225401628858831405746601882124312210075906173999218831610529427095091973301659612391140282088475868085680121487947321085370292262382289892092508326908931693486649829858246442410196985859267267994680829171202792768605680534797419456052051194906537533244122065702014986745401622112031418831909688079727852634106831972553198453683898944035544443596133550821046701766614916234607323369360375019356739813044300881842584758931938882019380649434620554546456791433919821277709007518287751129241847091862384851306094267215616535109148945171389828791143478364961048859489036682269148219428706933612743829338540634330391635488716668978121311770905546254163546076173094694225760474596214264591999644512590089690690456474249272408610907248113927901013814257781929677547364062632851666060465751409718686786377225579497098670366796381879725624917970161979450177686020231277959344835225898060512867672212793768355336080304549723956747272840284252077008786886447325581937145491158570808102593306514648842460693407916671048589876149718429491704973761747789136464906692829400569902483362395353560904231124154958975291703175566832370687371711913368732036100261227569713636065859456670914018412404563367711650042785323335910041166374565079165662275298096866616025208282571678206240835340087744451770530060075140098797242382755048663377956268227503588188637985174500871730756185030652632873951433452625035105375370865443802479079351584931446269411242143192219027657365929373846827933508751152951621787498866791591005355466220160404922604722583057276931097653836965632281904160284103300604216920604633563817054124326632642360368352928954741952997183464677379616073350985522489471452997862983187618979601182955839951702715944281836130621766213589834392305125047587830792590042230226197678159185264717866789926442309886436645406255369483250308566262161355544347639021429603040026170400957653629570733662111248266231495977385170330764615263520836554400188337285872256476912299477934948492205807537635750671021427753092018997725712620983588871009546282403146047823598)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123029094814648457650498452908021746897656876290308365134734586728169496117248 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17328
  rw [show get s26 17328 = 123029094814648457650498452908021746897656876290308365134734586728169496117248 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have bit12 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (123029094814648457650498452908021746897656876290308365134734586728169496117248 : Nat).testBit i → i=53 ∨ i=113 ∨ i=116 ∨ i=121 ∨ i=125 ∨ i=156 ∨ i=169 ∨ i=176 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123029094814648457650498452908021746897656876290308365134734586728169496117248 : Nat) < 2^k := lt_of_lt_of_le (show (123029094814648457650498452908021746897656876290308365134734586728169496117248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123029094814648457650498452908021746897656876290308365134734586728169496117248 : Nat).testBit i.val → i.val=53 ∨ i.val=113 ∨ i.val=116 ∨ i.val=121 ∨ i.val=125 ∨ i.val=156 ∨ i.val=169 ∨ i.val=176 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
