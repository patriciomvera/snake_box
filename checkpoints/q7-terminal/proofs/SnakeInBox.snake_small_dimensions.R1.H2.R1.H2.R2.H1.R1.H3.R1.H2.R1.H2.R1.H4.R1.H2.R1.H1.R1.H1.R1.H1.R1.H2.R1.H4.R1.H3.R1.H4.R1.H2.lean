import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81367350284303,151736094461968,81369497767953,151742536912914,310099059052563,327691245096980,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,340888606314526,393665164447775,464033908625440,340889143185441,464034445496354,464035519238179,367281180872740,376077810765862,393669996810279,393671070552104,19596021801,23354118186,27649085483,57720213549,62015180846,53959954479,62015639600,57718050865,62013018162,195732667797556,230917039886389,160547220000822,230921334984759,459649822396472,477242008440889,512426380529722,477244156055612,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,398961164933269543421546563,58794086468,63089053765,55033827398,63089512519,63086891080,34536232497912903700554,239715280654411,239714206650444,169343313154125,459650896138318,486040249208911,521224621297744,459650894303313,486039175204946,521223547293779,450852653797460,521227842523221,486039173369942,521223545458775,21745864793,25503961179,29798928477,59867893855,64162861153,208931102888034,195736424386659,490440443531364,477245765029989,490439906529382,543216462696551,208932176760936,270504288948329,490441517404266,486042933760107,486042931925100,490440978436205,552013629591662,525629111111791,512434432610416,525628574109809,543220758188147,525630184984692,521231599505525,525629647851638,525629646016631,552017925083256,31947657337,33021399162,31409672315,31408623740,33021464701,31947067518,31946543231,31945494656,33020809345,33020285058,33019236483,26577834116,26576785541,22281818246,3664450022650534889795930886279,66311590024,67385331849,65774129290,65773605003,65772556428,67385397389,66311000206,66310475919,66309427344,67384742033,67384217746,67383169171,60941766804,60940718229,56645750934,302267762492004626020765847,274910391472280,266113224183961,266113223659674,266113222611099,274909317206172,274909316681885,274909315633310,257312835670175,257312834621600,257308539654305,556419732115618,547622564827299,547622564303012,556418657849509,556418657325222,538822176313511,279308438048936,266113761120425,266113760596138,266113759547563,261707123101868,560817778692269,547623101763758,547623101239471,560817241297072,560817240772785,279309511921842,274910928015539,274910927491252,274910926442677,560818852565174,556420268658871,556420268134584,556420267086009,560818315169978,560818314645691,560818313597116,552017925607613,552013630640318,30507002302834934255472677865918657,25962752060549764190503218990452931,3723878398533908715133967536325,35421856170492501987527,35421892403824187412682,374784418815867902207693005,295012731564574974149791951,196734912055399041382967610202922291409,2525699939344351588941450088659,27451673835331179581654,309522645737434884140306647,3367337155829698736959615799512,1851340786573205404646491160354512563736793,33588581533914097254983533853282524,30506011840789485172599468301488349,311907879299243541086212319,23909610725211147210976,2416152802,10469216483,36780085477,38390698215,40538181865,44833149163,3490025709,4026896623,7248122097,11543089395,37853958389,38390829303,41612054777,45907022075,120960507810044,129756600832253,116561923903742,116561923379455,411265404080384,411265403556097,391704363136410020340699394,391706724319651455163306243,31289353326164871090436,33650536567599693697285,394124871286943072905269510,33945864629959086248199,191337842970888,200133935993097,186939257491722,472847183614219,481643276636428,468448598135053,481643813507342,472846644646159,481642737668368,235322603573521,508035851194642,516831944216851,503637265715476,516831405248790,2525699939344351588937154498839,25962752079892577304348280902127897,2357267556681259372349974155546,101210296604,696978714916347683765328088780951430402337,2476167837747515523381427867938,2525699946428766109927489311011,37635807919851809476901,305892768649057683332469031,2079965361398734984301899256105,111947714858,86177911084,110876397869,3733767402735228284338795843886,658865096222756303902982649870322852565296,20203726429766389912307142815322422,295012141304800008190693687,114094936376,473913975381508598435877177,494455678061052546466844987,2535607095586705494856107430204,24339961177119318538449310005236030,3644784427818549221701916823871,2416735834053376898483818205504,2367220645020199975997378335041,295012731600610359648588099,2060145022143449308805405741380,2476152119350389026210031046982,2198811231504886504403895882055,113021456712,82956423497,3050424500902124420003460845900,116243075405,301056917940763964056211791,24989077512599129068293972283920720,696978715322273208257674721511243397075283,696978715322085007521190044639684897575254,291385511383846930658562392,36750364204313750999386,20771653705709708026163038458679643,228513546299462681098326365,295010370147117758516138335,85080409585223917500413821525277938016,278084965896596592349352290,2228553225847193157073919119716,3268312835528038054057002471782,291386101679666085457367400,20203726420095426365493659035701612,126291426936989628764777006963582243183,2198811229291259190165929300336,116242747761,102286266738,113023684979,110874038644,309521760167592166357209461,308311653576219430940381559,301057360662582140735721849,102284431738,478750269027835068952154491,3819501137640591741,301058098658518453699350911,101211738497,3773396000105323967912179667330,37783490022612003590533,2535609512110016986025940717960,2198811231504886504404969623945,113022505354,102285087115,2535609513438380717716632736140,37783417958417406103950,170161387127468202615645079795671437716,470287788290532664729211286,105505984919,20771653705709708188292620749050266,67797605706495997883648211980384342430,309522645683402684265075104,20771653687573164220604610439745954,24015571433298488652639064568369571,302266581756288517379789223,2535602258555153365631918969256,105505788329,309521760077484981921517995,170161387157184808187556202357419348401,309521760131563365579133363,3763492480381354750471275680180,111948763573,301056475002715806500065719,309522645611327497235796409,309522645665370692764242362,309522645665357482517565883,2535609513290716715134036709823,3050424501049752422387882791360,37783526058004213338562,3773395998924588214412358717893,37192671763905632932295,20771653682737313368193502722331086,111950074319,4129922732009881355041239863760,102284038609,3773381483992414502928971338194,3525801946881099906468214346196,284130628156466261864092117,82956292566,3525797111177821447951515521495,83493556696,284125610047548079492993498,295012731672674566863458779,10385831768338971542009828030419421,2357267556681259363553881133534,1881880445346907620353327534559,2535609513438380739706865816032,101211345377,309522645665377284733538786,2466266734841771506305476989412,1733320387077744279796490441190,2535609513438380752900200042984,297430878405763610013012457,3050428136091370625695795515882,3773381483992360453135567819243,2535592586705838537843216519660,309522645665335495506235888,2535609513438380695726400180721,309522645611292299977789939,1822452069906183584195434549748,1733320387077744297390018793973,114094805494,2535609513881156618677163889146,37192671561568915329532,3763492480381408740881655828989,302266581756288516842918398,290175255597023405143003647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 263774594951254294038941399302589787663004478002434408748030252897230934215104531263976958080406358341880030361891689910140168003016704190823933307598147733117078392520098236985607403057605732339564925355961134374310533401704702605837433154742408580693065666802285595800407281674895087738609643676877193427303792684851055589185624536299422167897686613712840527828692178188116042473566724727058311676600158502107997244472762778021122244436323474454330794856319947500638590448370017415372983123839587296090330407794845346961442062503951415018427284877443729958610822607723601069488256300536066313072669583111576161542582310503451789064891380041215191185116150233090951741256461268596510549918356703199355690520604302939825902075848366419979432795178358560302945243451303657001007313001222641560416018091012133359154895876186128073256224805550348795841256228970227036861969908578488395474793850662270392069384014694116103732770176606573631547896718809161994279391896007427964915816134322758565103675664349847906795517644584348590000567205430182047851054770791766817459564001896364846429246335174100791418287636490204811432998617585908929781202751704354847956955606541206154009272665188016259749708866222411528459707835203564522861329556065125719464343539867873768548644158849583230646713598105813915088158694882420262303436499654545262157934977265192067904211999335276362560623178192274524264188685380355294532707018526028002557344696619667947316004499343638771105497365018738484250688909853930192340075828353781562512728036323943533087431012547168252071765977011579144008089611736233577856845644161450832753924449663776500781932455396370881135365884895768176182656461776768425184309745018435396888719161662158896695727935961019198499297823616438760106997498120085916543766324380941592472522900479970939691509351690800656001947199966066180521584624778461102672901969084561028923735829139779134013482800876642944852233338222192631449758841858916512827124312138092063393809334923131825841161024284905323019722834867381053447867320692111406248647305326910047828663142775279584909899073088637637768437063961941066643889776287083076976165939558159431398766606300729657685204133559207733784046396340834337719290622166139672699559465224613528325425639168176884780546765326931968637724826903857322061856327724372047683716989127785067100735520930900222252822054221284988444138323878319297909929203533815437971613600492202582692322180912196787227727908938804952875868524417645947459425083695433274295065971122215108422162291853293906801759244724315164580644367365985623876413673930286769419963868032627030752953356931464236361686952007341095590188628342714723430695676820037754777158864959337491191247214497544920967959179113157240094395959395945057124449851144456705703914872382329804528452299327232182625354677059093052030112151525762464397042399760984635738981970321713121548412918776901036615317419458264002849435562801250632300156391171368411531112621917356589060475558833249322865800606129254665783471819816191624799308086815875143186806757809739493442265835191802648759443657451509781770759067013261931346352454473590307247632062564255270618328441288133563443952336193076198002384128425245302240745866136674759008143064263328585640317421281327629478189783165769593059593833317849450209720143030578887143743282236487805211616521812290444712725251955940541288922669722158384606354625135344315724308408394108941846998721433341338558295846686420414639745654675631480389286964257716279054190308182272696998788878447303123807447605291143370653432654766567292407624158185891371304977088244679456752617244799177643413873718493327623015545656293915132051329427225005748517082883137073452017916721501925832841048831689281903687308752922483333338505722344617583936283483144664086727740401627100482662787920982224019013941510473299963320320644926002838391843704746996155633558969133161633784571372397237205804922515424214659247619197487898525814697859631766814826402774575082457053410625175551506486370759401319003922181244956552955088881703734991561317915197537366799179843980748730914038220565906070568601976617993483170880110952859884845395599274717111208368128275876480459562632202864706530344679236121704736467107143485884476325107488868002359630881154983156253905743175909124060038767111569410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37192960000856571286017,37488324078818037895686,309522645611314291016176137,37193104116044647141902,33650104160455031427600,5397395638355251557166957296275062692178432531,2357267558304590876233798455828,4159629665732441675994727584277,3179170265135377921183987667478,4120019211105230444888229417496,24989077542822864908519858592584217,70456386216624323759461067773664432669,30506011840789780536712606355067422,111946928671,86177124896,372358007887384040822149666,115170382371,94768239140,3179184777706134175467579642405,3050356800613450062417428124199,3050356800613450082208637424168,23041411585044945912668983036088873,30830530399284500837729454481379882,1938453072505124126963317885601132298506797,479948568225676996370371120,25962752021863400093056740364948017,24989077512599129068293976579412531,479958604479581744309408309,70457359891139638563532955323616924217,115168023098,3733781910583005487027845075519,37782660986402049331776,24989077512599129104329370668143169,116242682436,696981374102832873534428389390237650555462,3773381483992360453135567295047,3060338910847023991884305273416,24015403004544226530929624579445322,1938453072505124126963317885607733932200523,4248764971648702732978275488335,22717170333583424789525594194350673,114097164882,115168154195,2047375332365407694500056957029573159162452,2535607095586705468456820970075,27585315141253940271372237661672028,27585315141253940271372237661835869,3723878398533908723922275439199,3723878398533908688737902826082,459410555597551108461859429,22717170333583424735482398665904742,3060299007143878265344639767145,28558900509164714133691705498047083,115169989228,4248750463800889492696113746541,3773381488715303467134850044526,3060318349957280364977865233011,3367345621852282965716307153524,28883270503974387380156560709915254,2416739461273719756106645017207,301058541308290038167605880,3763492480381408725488492253817,111947453059,86177649284,298640689452888005488022149,86177518215,3763492480381408776077034001032,3179141250915274771736566305417,3723878398533818651929728488076,114094019213,113020539534,251477971261320859529286287,249922448552422044946299815446302036627,309522350535497504375313046,24015571418791378817272311907095192,3723878399419406482655862362777,372366714822651027402134170,30506011840787714231125196656087708,5397335743342004957008384139956039195459457693,4209126706414113260084252512926,23041728506159402222755220095013535,2535607095586795566837647446688,309522350535497500080345761,11419321053235164496273586869094046469088580260,305893801864919384413311654,170161711576679084805504472804367241897,34831632655246777520811,3050424501049698372594478256813,111949288110,2416744296976998214634350711471,3723874771756071478709736739506,3733767407458171298338078069431,189424401348636873194902144500269454028,680645824944624516937202231289189549871829,301057360662648111433388758,696981372074324490308988527741520248083164,3723878399124258614864468775648,32470161148251430589154,2047375332365407684828060050160025454383845,454574999821002989960434407,37192743713720954688237,3763492480381354750475570647792,85080734054267234404707669726008054523,114096771836,33649779844097590301438,35420667275173707649792,36601258895891119215362,23909718829193849737988,34684040540910610682630,33059484033738884518664,32321614270791040504586,256314707179050564649095947,24339961183164980600127593654915852,295009779797257605867541261,303476393019612087007187726,37191554706249824998160,3763492480676610709047746138897,37486702611429177889555,470287197922664710911759125,459410703171527897864082199,3723878398533872701722326569752,680637185043761743939122031412482794525465,30506011840789780536690616122512154,4129922732009881355036944896796,33060384698677232177950,270826834600862953365213983,170161387018506500564614454097651405600,468280382616925646485327670351186534470434,170160656643771133405036231334167286564,170161792765760384472799802221913674533,170161792755850819529418686876847149862,170160656940913015035874945830775132967,20771653709331761641033279502783272,20771713130453647339286474660746025,20771465502551238215948732070597418,170160656792329983339684554143172367147,170160738011124260765856497903546897196,170161387048231577619310064215588049709,1393962083591568819406597156932448241292078,170159358569556499698129098710084981551,11419337390776298439301271682555861654006633264,170159845426626023248704227000345924401,1393962082374445941129277633296179308237618,11419337386788614273657765504301527856995603251,1393962082049917483949798753707875712602932,1393962083267060166837645953644792217572149,1393962083591568830284568350222675991040822,170160738011106120237734411930487722809,170161387018506509419051609478236181307,3763492480381408751883483222845,3644650234838908650420291539775,85080734133499024581226028607584113482,30108185147923100734283,32174472685761461818188,34535655966782998516557,34535439789602838221646,27451890065298370401103,34535655962384952005456,31584104809011551474513,29517817253581004346194,30107896891158669955923,309522645737445879256585044,33945288085635041661781,340930363831959589640278870,442485446296811935570006871,360275538129070279925764952,319167042135229309839872857,423142632912737698654917466,423142632894712303955415899,1393962083834928020457384231756101802759005,308303831273901293110203230,272040779628476411782599519,253902021312832249476518752,406213243949297436000260961,324003336069786156507730786,372364058473490014717514595,3723878398533656423386828149604,1238086331854510674207962862437,1267801729533547841065361478502,30506011840789780194313689543512935,3763492480381408787059264885608,30506011840789485046408510727557993,30911660032861337989466484223644522,35049271596843900279592537636475755,696981374102595161235098419262847787504492,493256788495342665231176557,493257378863210619048629102,4278463445251997265129083442031,4278468282136083506145896502128,4090296556919147956344774660978,113023030131,105507099508,475112864947218479671546742,475123491568991181428036472,484794898125908214825685882,108725048187,108727407484,109799379837,109798921086,20771505121468789300688772946170751,20771505121468789156573584870314880,20771505121468788904372005737567105,20771505121468789444803961022026626,20771505121468787679388506897355651,20771505121468789048487193813422980,20771505121468789084515990832386949,20771505121468789588919149097882502,20771505121468787679388506897224583,20771505121468788940400802756531080,20771505121468787931594486225539977,170160169955072324755147527178843263882,170160170054124457287301640017537635211,170160169955082000589265299874407748492,170161792706313871307102183354045010829,170160169955072320327928949488549893006,170160169955072326526034958255765820303,170160170014510376030097413626727732112,170160656891376066813306240728840246161,170161305928483383666903922228957254546,170161630447037042093702762979015758739,170160169955072324459999621999490372500,170160169955072321508520570205961458581,30255578934535570723734,34682797512225863111575,309522645737428285192541081,36602663928806581244826,1393962747962237240716470127823207800738718,3723877189607998938343701517216,9817716331555491812103613364081571,2505885652097600298778958631844,287752387290192793398776741,35420883269812655395751,424348016777308802272924584,37487134778853997384618,170155301622100186858751759425184666542,20771465502551238810423882883503026,3723878398533530386369204687795,285340734711818994744169396,170158384548359941912998477379254588342,388084079742198385351594935,302264663006639271734514618,307100217017576215792096187,3819512132756706237,2416735833167861145145346495422,2525695107773648276458404778943,2476144861072528324441068770242,37488252071820866032580,170160169816402486404263499115072820165,26043881732822558899625518589285318,14273859930313566438534378963710270643708629961,30831778316589461103425851427263436,93546542648720024040621268413526686558820216869837,2228560484715800079741590737870,85080734133505068915752721102109676497,256314706512447436019897298,183777976401605026627982291,11419310164199260747137118155384166295464022999,170160738050738342613518664239647790041,167502525477800362327216208234809529308,11419255706391426855921404413222686168708781022,295011698492852656843920352,2347406355559875410397355840481,2416739461273719753907621893092,37044413121220783444965,2476164203885642158507327034342,2525624985795799388758018593769,2812866950717532497529962894317,11419255694424561384850625269688748401808348142,170155139362823357645388367847174312943,20771713135289940895540951555740657,11419370057884171926115155045980233318423827442,308312391481982578569745395,32764300128355721909237,93546988837893767003033453357733636833087416144886,3723878398533314149815147074551,2476167837747515523384649094136,3179184781248305380766711911418,264782796933714012697236476,308303831273901288814613501,22068053988433240810523809204868094,1393962082455684558168829451510636993025023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 49997447270947507157900714741300852873665817076072638816083037782150790330588237116960486599602681730089588233272884055455091938464364106730679092717328414529903753769133771641246747570182329889875996943955977587486405857564776502455892568476867731089396409607652511334770539504463882077809283983715688520023601254229911737328166104359209957992291381144698379738701316606713105752040047154272600713616918446794957330632297172314798887521191840482654698134568620001890014848114346760893338764182959424561490137750953498682817411077996399303412228821442049150622048203002469954161866638525090889177983616524906913685239331874340375681439594780723352102544824606015703353258096115100982725704776478432917146049251382652395205242045529501296632434697014986182642220522140660914328307362102557218572402280403953050913309085709876141293955859726862590826044568932474415374746216639143992617844528127771709352802413222960187427639546462450907176268057385747602424918974707714608649580670038291751311414106191558075759040668231024897791156375211280980014252026342001580862057634517342514749932238772077563971957513367481723403038619764758077065143408664622767444134507212073919321158103028811828212224278865017299250791424917051457291263255992450103545906707155257503799878056436259128042718875357859584048335174765440406299170156751360764230184382819279595438451476380906539163150092150194931957839417576565589562678962202713691437607304443454686826961506390820577754630460377375856678013904774166297476739053324731513547188975442798760616502548360098020180355531198386719667864303872798771622372135853157594180910549694973720239920939311633205598123738481862783598488654995006272897019249438422297861224717624170248318799552681447336471333451928707531365651765048260087479516560895485002565068469667382396445503246910387382349213414391471496551955693092750693325911936171658411883658389664411470548330683190827224150222647870498989865803348722304486413824386291809112146885145818980205871981821642182051730547204595416876977470910416234147143410882358724559147820084301180538783315899943588865723685098495504538858429194848426618431722465533548498408983158394220309600247713011407056480323763969781646850911789997033212062835898077492039112220075622257147542300014373153336140654448908343081756603924420591414460932865550536219649749695278449105768828011753664623092547038391412275066769196413160891373384739641692202575795519759856871114179473779923820253847548320692016569888362395485821749626353794130242436333748907220910637397069852536597422236490649456567400418755754523723134616098912540939294609450962574664107503315904858462923652040921054714294759414391349715796960739144762265399010514365554841230596390348878167447997904142898550469776276371683377901798117712932744950470759913368282345802864166011827849116158547177488843717700964170966642201007388595045944276364801014050844842570572607513273698839319492067020728264896861558277229943491541302478678969561192099262298116418382634434093100649092262477303943644182045121419059863159769285319976808112751430024395757896381528248099330012587690831320251984981990813557170198808918581970980614787179647700820414925726871174038327466495646810197856754250760655176413519697113049382497645361698534427911975036223794398401117242501804804544277015820390955362345399934726313299672810219729693370532408460967451565666577154526862713418482673631733218718653576656060768713935271981028282591415251563840192686268037711903870816817298588842195064581342445913115168707368933294217719959884916691678156650426761402975196142746353988993626277365164164044267019344614122773079703887414365377810664879001283030520830170799038518112569558750379131322034429319215480704676744820150995177527678609739883270432690353873335203882423742130674086194906290139679979527540057310268066708621402449471281826408166308902337705038116680798371863598785893614242043394419040459946015199333482203353880354108227466905535350205808656193022091356051399342476361250657551597501202451929085)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [170161387018516181415904336870339482624,411048357058066173695497218,270826835087190140470203396,290175256011325970941252614,308312391481967185406956551,766330354821261592054796724805383458475169463379137548,277154422952952319775224271699651990544,83315049540807017343475755662341385107510759035948,277153449070441320806481346283101099056,91546620979,85080409565402373451361176314947867708,5709649634589860699391478786239914146945471553,2047364697973484414159784232609026472023107,2069153403604909313644324564816465576989764,279811905220486822755186768686405522502,696978715322273223973710376501422668944456,28883300214535773545715035251446857,67797605706495996407872655087577994315,102285612108,212794558696989165732795469,2416716488878863639192084583502,24339961177118137820708011818652758,29856974723800044570495395517994071,24989077562165678022353925388538968,5709671416650406949511644987904153799609717849,309520579431788082558932058,4159633292952730481638818845787,2535592584787124932813792482396,36601709328421623698526,37192005138780329481312,80427868072397680304756257846635304036,5174273840196140618334971227265175119138002021,82955900006,3060299007143878265346250642535,277153449228916991009307096971806905451,33649959783549092664429,20771534851375054020843461819470959,37783490024808610927729,3060328026086924428792954492019,80426732138609165279380033112810230905,309522350535433726526887034,95841588347,3060328028448395935792596391036,2535609513880958484494896010368,307100218566825491315856514,37191734672094974874756,26043881727984345999176293940335754,3050424501049698372588841571468,3763492480381246525530747344016,26043881727981984815934859117728925,170160494651867588470210661073063253152,4040787420632753455921579234466,1125473186273193690495435806302118689965776031868654758,286549217719415877519021225,83086567542033778560863185592665511085,309522645611320897482626224,287759176754973586400646321,2069121502376488532258625379062502541661365,960849642022673975948665483648829238637248178561422533,170160088934384722127148676821674595527,4107742508908418248,1393949454383997160673814283306614998668489,1393949454383997176396785914068509061256394,295011108088942715088803019,11419293828651806548429214877878296882483795154,11419293828651806399818381723750729738918532308,11419353717683608376422244316651456408816686293,2238421686427551918456736683224,5397357526731373475494443725714463767805498585,295012731672674566862410970,2535592584787124932802786137307,85080734133499017202366262940108362973,696981374102783328122250460749541778822373,295010370201160965587342566,75529227005228871135702049142757231277619619600500240580482280,93546988805215359798898879846538368939843917681897,4209202875824514885406715679978,3050356800613450062417428780267,2297893588806168727225953850604,309522645467177112707241197,20365995605281247586097345128961266,275662537807290264305571059,307094757591989314265683193,1383065732714675790372481189285911813690620,85080734133499023252970383310096471298,947429195426357972899016057920064030119173,11419168582137899388533604985672688373748962566,1393920870870346106279631664386244720956681,168831266200521944557601466861577606413,36455018197933184128271,93546632004192519030004224430095685753732301821203,51428099071051057594897567841054563569915595877309027456423191,27451889966313866499353,34831632655242214118683,2228552013231916634714707072284,275662537915365662125954333,93546988837893102145527749010543860677487082837278,277154422952952319775224271699652515104,170158871742187855058827838301964834081,270825063713431874027033890,35126023839124121130277,32764840562511371801896,307092986488422860904207657,297428959638095568348845356,2357267556533577324573147829549,25962752021863400093072131648689454,1393966071518984719190016038306743790048559,309522645611320887280112944,24989077512599129068293971209983286,3424304894982137954728508422502349433810074998684121817165307298747704,231610463519859743441903132958960954092970981413642947421036855448309809321282,1393954107412268017618216814198168806462788,2535592586705766480249178592587,766339855786351414540032850876911668983846278100620621,92085174821282231515883222930905972139300396242265,85080409585228759254296400410623382877,295010370201167567220512094,34978918342278345528672,19797899952564673418709661704131938,1372184672503469469728330842999769879418211,34015850403701340907669762401086678566436996976162229847473502751730996585,23041728512206245164304390127392107,309522645467170511610942828,309522645467163914541176173,25962752060549764262578405214033263,170159845486051987773656710426994120048,309522645683378491520423281,13203043050516456731780579735784010834057926004,20122596786517113276116318117041543,28042438110221288936841,3549179592655148451,507767735956113064852329892,11419370057883847407482908766520475053551490470,28272788621731701250578392148647290205302311499095418049773248540132152746,93547479514185142739070305672543476310034846520750,1043089251941030424954347897723375669089880106849416174660222633483382954382302079735001552342,680641837260320210849177688211651086849497,15543233672049552428237868643107610544268721809308880750572784125135704168395002779119,4697656367996332219456790859819885079845831014088938751481715783436925058059346734276912631650360496110212607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 909149246101086181118523641085515817716995595974424360278930945128064467791437837311038238137124442968880327526536183410912774016022079494613777506476812272431997212656344904461397711626653602499337222718298092615292709097851748954017579953330167372110535736631826258509538878388546745772471650927030118375215327324209370118852589534926131805869709528580340218783217012861662609481343947231236018907727532178765958422557756433001704812714794794823780435313972182011343167170919229783178338545514656350193018987514679265367185435476976996954126344435165263636999123820029545697241141779878229448744225858182157961384348328258512379621984210471288423622841070958579060579840553501044182135521824776845915843681721964185825766375266059041004511762489785116416549234353642471811906317986140844545209813530603671176875398482385047035538386788353330389999946431847861784064483090807652056215196886640867598872969100597434245673291127278625007427664131391635435027784108086704846908029543898440411426457495515967658408733321913149723456801377678370116153027696441116726203236850320272249269228584586482038260952847077877102905913139072059735711004233325435208299220090593537000177339766436537899647186082841212801144328166494305307136069658744588043629671512099378498502101799297623132765635932480945012881347446989882856264741826939104028249912568763763559028734616213139869617509908336905691084722490837036059090786789932679147098992763076154639060502135277257983840985738748651394868664592938221532380827855604747574716993154207521440837367440912975518815388065514421958677522789962533488234875292173225379071853875244113276859240057096298284033013360761297164088430225721726014968437726731353390006940399362615728059318532446153705578826479519951547236227761142915295075754372199441059824834621453110144946752896248254558665847438330740508657815870713965982021297297567244802557888277488675958467394453530498600484317526429770966386829245854286079023945370041988808238639063365829795956256262660900092228293026221730530922362243541851420308620453927013430839549009953885128187793757500537019135254003474155652020886200218291176222263832393463485701581364035689742468906477202303666250706961726331975995094836567031970495836902082133662438105895150812264172899512539949603246830258387011272639679105225192458832686406566901004425497533166907227028114135426862673755639932876200548194292342185137735655231310514430645969256682122588654060231096866969965105707493494419952124662704551969369465800271331887653988209869178753530870176377478578526858950428974081756058582245483385748727068295268382010168979265497159935966788236142989177396574330687726208470348754442415334993152915208785843383573702912387202293904639322716529136058343384384727560366992011305861290829342150880131557224738058238026246410674548736536099275190914932773797722047773252233991556785464532462188364537948093182664266215197861582228807517671321209059966534164711098516868519107494787161241554732050493125844100558385277947508093965786689840354827258420972939629036609595158263222137232406975675189576410290154823804151332499181355579785846569166126459146201343702577827908842157502146837974591255686979581517812642304778136593893767365698129568546418400803173545212146741407113309120762465527454255789044044628069323976608257385960781857907451862733397574608914243044534402397102479257832447471269252)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1361287663909043520254777381361671472125470,4120019202840044132796371834412,3060342529211758617482721498669,2357263929903800535059519706673,20771713134086033581374600306398944,227305653569584767202825954,231612009524524681437763075202996211399248639330184552667650077251936499701475,2476166622032429292946103637767,25962752021863400093072132722431868,272040040677724198036313981,1393956766111648502695700281602192841611149,1897365582024313055056030097930511785415171774537511286249188037220385145781917643,35420883505112438839247,222465965398034580272551888,93547256474063390129388894138059960662637544183764,15543241092694145692182472101056492129191827987649491867602899719814839128296363300859,170160413452943216847053412085891045372,290167581445112009000785917,2377069745223820395227311806463]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 195949735325393247312035753189507460163610499022904772959216560602972924273692848891987917576827124233044032981296652896757028887427211521750924300675442377371106892026628214592191481489307404674851776959322957757136415759818733117238114170090350973160632974067160547014491674862416091398052013130106159452806678547385809081436583165823965335245426948158108168451656727747317730796537311931260659727815056152057099956935134239577035366493997625793860232125581479126981569468842322330135816106236243769378612713511359543717231958022882994316996706662423385921924601540083321047270556946578807162032566471027148002250996483408346530442047653398049980657559416307598737716453241914742371238864825409125246179398196267963479894055530624148414713421719448743958332249159015414341479156122276967152882048163422389347108355745981914370403310510017783549782770349289341877020316120250858464723287796415710315098674306403700530931362465734042796283581117311306645768822904032670941607748498188045117205843067652550970427636431542150774307175799470185240505545088559683930886977331724485831544890382679148801567679164006537525733110909249461605580540650890220270995448994840908668542535867339179613440301104880120078052083001613075420345777925640660815934559814770790388404704919930197684986661593530232299909177637194607668532028699370540915223992885834015466790517019250575735290601846097359029181023565585960430587281178576188053955900826900653983778544788540627918166451767912739230148407020016837292321520371735039592961817474416534210531863618442495913459287813850767866573244376054695672517137346866308765132654358621526747000650449339438997872892003919024836972164938724268249996871695583160270116518979949640114428442966439140300843367337666589223323947217095235680661668031358521219847467560206357481168189062376149622058674481393395661015862505709729008364645916389975209552998164428673777096705836798857563544802372151611056333038460560226598515062501465379951657778478323684627301607289471190771837532310368102862460185519826394980669173933153662770550632390699526729450265227019577336742512846077529055815190118534057128663417127087933767738527199220165185458362757193313803137543905700511664826993472024347332194600285785799593578595863447480846826277515967663983084915216157344797399694587425572080475938127909726114057459773333292834713368484687245754241945598909337749390689092235011244760247614188970800124973086530470414547854461185144566906287359266799365630356352681422566063641729677963324600299399878202482067969426910468395180972733137810698441916629650705151273726251360425706130117433192088201996987355788945544753518489485814996602659664308851240804568528840521293458118402990071330669076979220011894903340276623011550011046955668543345695196497098297621878412442019864123263431060376505220360356583588862244902998143068568532899021684859258687470203889427951125550273)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535592586705766427472620460034,93546988805215359798473022426327893779974159308817,1361287665045185277857747925941283349043225,309522645467177111901935683,2535609511666448367960056043588,1393938818531373935653829749965792575461459,28272950381402865872621984748996969840156286347619922989714165112532539478,680641835962245996215470781043838336505946,373576969978889226459945051,696981373615926277933396179854709102352476,696981373615926269470915442552304879704158,93546632004192519030004283671888083462650664294495,295009779833293012843763808,33208084954392925542498,766339122760579029210110753493980440716276656821213283,3763492480381156550297638574180,696981374102832879578614765605614494849125,93546855044315599488170627617220496167434517715051,85080734113695610434880810926968805487,85080734133492979066594167933251491957,2416720116099134423836301367414,3060342538067312797528396535927,85080734113695610434880810926969329785,93546988805220012340411691580313539942710616234106,276876482852898333780482171,24015403004543931401038843736168572,362693684952231313743911038,309518217906306064357267584,12668184528524910303228823039362458004822038657,290175255524937218701301890,24339961226686310250395827815454851,2357324384901914691888170342532,123626479682905264308842688850356738182,502932032605588156948682887,304684728399169200084916362,19311171596153290128352630305921165,10142403264401336522611082166311057,28883300220580402643788181124978834,2535602256193645803445099731092,309522350427382521721100437,2515686400138556622119386912920,11419337390112333567640555593542591352980347039,34093618750726335109281,170161711675732422870376417535500097701,1393956766273927586568199641107491880409255,3723878398533602380191299311784,3892234614885201898028365322410,1393962083591657912396863500872392596232365,273244834714925284021344430,3763492480676610735434146158767,3050424501049698372593137064113,24988522910625383073479552463050930,23041728512206245164304391738005683,6277847120962875677008572164165985920830260198843300419771,2525667303217666907345894906045,51428270755454080976479380788388931580612362272762444595828935,309522645611314290210871496,301057360770741099560048841,309522350517465500525959371,4050661917871631396599383660749,3050424501049698372587767830734,18243686561005654557808087485114705637470836947,1065681701128784267321395332142932783121537472054204634,3773395991840137655824617052379,85080734004727866412416634278225385692,24989077562165678022353925388409053,10142403264407387126731452154419422,304682366206947704148236512,3763488853161210035830299433186,766338759793916995195297636851003382022035096609724645,11419337390775730343573595509808559200059234539,93547122609697185131290921891600773787037497792751,170159845505859021466247023110588700912,11419288380809973328594634173062332939409004788,170161387127464575836852860325830826230,455773889440793453876877559,11419233930314110586510831213802512503359117560,261155133526676654541412602,1393962082698994187214759914986495287204091,473917517318526729293076732,24340010752750362402902629859858686,30505942506473073864504340678744320,34241282748907394603266,2535609513438380730910772795651,93547479530524012208385025306272501893266780428549,32617663014660034664710,85080409446521439774074362294332332297,2535592586410672580881959852298,67798741600669224645452894423341996300,3763492480676610709049088317709,3763492480381408725489834432782,20771673464386661628405747149412624,24989166711981803550128392893143315,696975391846130435672271264922239427549461,20771653705709708188323414859716887,2227012519653604516969650643044061765900568,11419370059213156562705066679368673536809605405,309520579431796873013664031,80808417568,170160656940913015478596803599804373281,224882634734066326877935906,36602664199287515420964,33059303711606328695078,2386991415807583766335438625064,93547211888902559889123075035913672226766094833963,3723874771756359709085888977205,3050435381382074904257051629954,3050435381382074908655903447427,696941492232277942986023552320022304397701,6277613623053735905080303247773671592164830528465651276196,229723357652873638582655402,32617194543530491058603,309522350535497504375314860,1393964742534457028115552235695344340146607,6277805189380982863109308941491217813481116567393904007618,28558900518836120726619945607928259,309522350427382521722149316,6204275331683994100723199735598894666247175311924426250710,3451289533056616852610563986085467606845686805252740379281939481565681,421293362031670477003535127711239551244702287259950390677907347965,1852167468175300201683185539583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4374091116054799949062197430013248818852798672434416913051631569202638036943502350497430158431543074481552336541618620505548010908222824529699252311496779295863365743601216753888328308835303734126783361024014248524035490628067064578380139519775451684076150734169488623555490003647529784299562138002531461668843016260870653159122883312116874181532967318497180269434584002221488241571884563403612218305728386672138076099127021655639907158715162456353726113437903039268029832147374608572323402838343989165115160976956161236383775256335089579049451994664268497796192825273447492475184091911801541662773479801008717411312736075188554785834256503852496108085472447979362665596034338640090070367730059977254116429676955097489750309534851664463847967309607068622897474273178819118762901116963844905473933190100686765930806582119343999959809278721256133559779848110199870391966906877627364266764784589690102246063234914660363224918684912828636423760845007134044170642486835796097832626300955348502649715098265793656208191284527717856209642050642607459459270941128039829410786471534470818378633304829833617061913931877917357967771567370296699183898000804410293597596592889562822498994174656003185403682653609519308247526504243379333694420443069384175318470117625649788978629579290483735346271493993655341522203142101213275071586363545900842297490094272996039163183795539102241068049739740974072759955626172043197365302836502459147590233583615022600347923620659266472721453037969509704170336010845063921481398629649106228793086548551747925616977742786661708447215799225220972784369538445295293609666948555733547760349603684558362605284294034873631467702331587705070728689328482331328625763548978464870442770863973359333923203586976384314430160989992140165070184058865074914057804380362323855789960478287505367628432443298981326713713160894387962401099363000905600738351544790274570763484104745299860632064746632117535063115587945270514498501985849211853038563418314516656908107596145121942076786238852676424505273326757877981467346047637434900153976140198492747257796935456012230126629233001619161192440671193722950439636269484907420490990089748194429609758532192106378144111312576939726648181383915660456209579916743654179526212538363201192306689570500301533867281107806051119840617243532020218010471260651142096073463774963038835641225017611162262364413144576229104964074323009868955212375666048856928795792592322209556739229653746306414830903427007304501776600433750069589924959480262465142291637029561199203035719809673413092192798103543191751128447823840534401252847071232256453974064693334228963270975131929244502986022276753023902092790469565417924983670261095681855218106207507907629508987807237666798053480908051504760749288455803844013390232747511740742173069256751403739800224448469827138634041914786578675635619784933966079351738269353667639501190639476236848033340662078061439596435665298145394113479107466863824505333037393652553211179608052130729410102825093483362382245836647491017948315223846398873636977163730226887224444865832656316438347510051838781924383432153016136168258626536481981410708096904440801291915879349132486529149314199423278164220286175780121288977645985741696327093794704341928363150614788948484631492397789924248586026014874380421349917972012564779588149037)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [766310256720426746225622360836859278870485276677806629,170154327997114569674944988842454391335,3763492480381156539303864474152,2060145022143431281212756728361,309522350373323924439931436,2535609513438380704522493205037,696978712887878942432932536411244400220718,5709649621959030277442704766348045897815595567,2387032521352242679496432884273,766340221161689959226980478446529695238584878319245877,305892030689222742134889015,51428074569083163004859035645443057284328469865461817469016636,261151591625707115130427965,4288379048182855850182652729918,309522645521213711166446143,305895130138592277502958144,1393966071518875765957825775988516130101825,2535609513438380717724418382402,2535609513881012525482542340680,2535607094700991517154474826313,85075865751010491825319086883372407371,11419337390112333448789853768627360248733866572,3050406367162404153156858976845,3050387024349290319090063022670,2535609513438380717715827432016,2535609512847994848568916417105,3050387024349290319090063153751,1393962083753946968705089635530011438750298,262368634679266714182949467,170161711675679224230994929501095238331,3367345621852282959114673986460,297428369414349415783275422,766338759883163534791085469258534496020722026198834080,2416724952687964710671736806305,23041728506159402168703226862934947,170161387038312338023610018908561218468,631625224633317973171051548812345892019111,3819512132757789608,28272963879486592319222468203028749023408602495058722812771994361899424681,256314705953921914972576682,2535592584787124941598610725804,28272909954656745326887167530599595444318493333844788888858363800699247533,2535592584787088910602568506286,11419255703732159567950501638871307770518018992,24339961183164980600127596876307377,2476149696628070683185024572339,256318840006457571466681268,305893801918969177816832949,28272963879486592319222468203028749023408602495058722812771994361899424694,1393962083753946881653132419171130564910009,170161387157097756525235542685967424447,302264220284781517201021888,11419228477818843309032357417237943195710921667,2535609513438380704521687899076,391706724553847431879596997,2466275188317813240885897731021,10225109599637741990550980380364518357369782053277582629845,11419359170175629745392644529014649203853761499,83770669273909663430756993022941996572589794909112113895250929,238184952586128548187151346,21371729468082940985926765102325171611607609176889675980194455823931798947332099054591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 50275109095150719566805815995780088939595317155169924409267966933620316104669740360410001545728459829568799244005014067468576129580194579066091410542458249201537975643589234438730572340580437951624872650094569569180652725651246053709199778200119764611825901218570989887260787884055883654571365434050273382435563787787179392934854886505874044365243052116872807809845025105679791664089889844893542344466930883515660671697748273120167791000876214001057603758836543149615652899368094928970531597437206950652441502781997393702081338514210449245067049811734013029187183328312618236227488276179865073570870438306291072287114272318100289867934253310857041167701694530411981556092918870607463075195869055058920651781158133712519688136479989260171756085637768608110623395863232564636388942050513675867024015651757948369859195138436966839449992940030162405056392696733138353682549602055451735064730287654467591522804794741989161914703731217625569691303379047756679973113589235343257045009911503303622114940812829648979888332600238531308617612691243298698264123856041457130569588340159539204586964149409140392464047732578719626100338505548271926108657775285282773953740313575395400391846076553945172382228519147214930673682666042196446336547451197324585306900535506021295175657806955620233402234803315770938819332691248015549800589696847221634290387505690460875137380648368935861778763401497469592143414717679671997115222693211196723054751673175452463955475979705205095236158913581497804532239646136585590618644330784296568970420884968336688389031525618113043981504917599338014814529476846986947516545236213721036590932215335663897805083323110450314486789309025422391592223057993069565464676791402724566362525099303273760634362208991422673753546092330401285377417659594774380147922210561683124920343873908799200595490015268796709611424400920979446945344588332252930512483452605029295929875427342883378898091785768223702510280315828404923683060615979709635575583203577589689802696727663828138795685057957626607698093919985814089622335379000323245329788425585641838038388105332457129875629289833714199216146931126185824397682436140846234920677977150769874334558134859198509140382871867201462225418844435162348454820271979781296579504819832319807849493478350889747315937586884219631266084884627857143321580661421455777651126137243739090251714079366048877685409734082294913739502513864725248540962974603104257132566896471729616711213931143409923287264073143556756164377963065391850885147944700570672579085592166167422665620438070058425342696067758275706623296268581731234951772776553378100506357989560826291611010603350359989559873767588503350123276241629514162898860529136104407582960403963078622113069605061318967067558860408032242905975922394249129904618787749114982660976123543837178689891434447801790204286402075143255288466686217696518650060150384574414417737650426811508460549435178973036955147304431341534726746741118267089229029356931434144590008890272648088213008577895038603920152781192088126934488777728980138688488813130014148416382855157)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535609513438434760911355878536,28272963879476749750135607788355517944740112784744113873871205730813385878,2228552017806835285576793922712,1393965407391774560748002808944801324178600,2535607095438789189509510110377,2099763938661282206735015779499,1897366487865162434200807999263023370181364622711761547239611950357542579917692250,3377203194720630711663431949659,479174071467806077403963278084087413874013,28272963879476749750135607788355517944740112784744113873871199132669877600,196734912025631659155565027779706821985,1897366487865202928423061767643935699333484625021676677369920344097605258777861528,508966625503837137563950489,2535607094700991528149591104926,2476144861367676229619079421360,272040631477986096472169908,1897366487865162476984529140435801403726069817674212686774135473803824559922224625,1393964742453139221606491150498504560582130,7356697035660283250023828945184620866234014079973206171124,28051892277319428494933983768271656084204820973861490945393158795945451007]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 573864556364685875135141726906049793525622813212761953513158334230142310443758381473545239881392783907850799436912348857130051335673304547713655520411342901048511161575337420032217795049672847521872655706274557388542856036308498726283903605958968464276604053351428096836155208646277608328698290993970489726531378201950971931318928505004526076097830972924975478754625361388025677540854637513833413907592795315385089262349292541640860007301487584631130582870392793716389567409569926173740980645176216526098445450869133249531206469326128880009261736131345293106403617835397575355535364345989161617967166505487919306500675474467900750450368591632341024232584267165084318817419372120724511869959503784183525138468749131022028569933179626113957842263437346711439819588750040439323122645498150780708212259749519562278230360646484021870196206868412289509961887543731061860012190481394274450202802082753363206698927518572292703623092661917840908774494100015309442170016109949067694349893491990984788382015922087564426232162897476420737089914482946956541661538444518585045414238687095867653033837297200067334302416319209083803151689586487402837254213201068823737092969083555507292571552933267541512854763779201085468646406450817095053447839243223229746145286949955692953854586932420644472939739788333063705130633601205143244321692694678378906820001177348708092939751232477197115828945347045477291280406405422566344748988917386549886691520507707386284284618458427132375022997349260817754436346837950544216710603449607446979833513947658937307629600247472462941325278418269032331968583405776570420569745304663390843070152912617632332526893805048927840957063247620137986334889688843812558649912149825609349478968248982194496890873717462116844088557125598853323118914603619848912772807968969296696158238966229231982086006329962248728363377405998741213312223814072119331897886816074754860067638648416844946172023911257979757332035268094066408672827556834440714877265995941322239414779362279074450887486166566641683614814357891012208978045257053048021809731709390474840578514391363556131769134044932645953823723082359393339000719956401010739236663334832265851248947315927203343196000283723837084900940654387657786532751113985954514029527800378895998958123213114382446379867124673226630645051674729188663164795148621130888103705850647592638740813976108633260749299825881660258304830938005113175560952989305640946326693991285687296348271072418700565299531234614079140844811233320347219857450571850777885776792627556541378154226995745648387204465010503792697327437697080394339403175531215235165417064824843088066281302143273714029688173370394355166930081664460028500117670536104285834360942707909721660911709350292458424237626997338736000062796948353339225401975421484020298983514286455705797168226991270000555829902959662468532864568788514308508676805335558893778370945530224286466696449608834963062736361113525676)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535573241236033231804097666581,28272963879483378443133950222477665099223920169853678406784428776228822600,37487819466748268158538,31288416254140858670667,212694653870081251430629978591428779596,37488107906035924115023,1393962082699113082659826663786770522152528,362686601186334227162308178,170161387048213437091187978242528878164,309522350373304133230173781,2387033729982914386746694344281,35049241881443712377145271124762202,4413800345921789535,35049172550757030853708322312134241,170161387176995477069626962895728025189,93546364357091317807044689427350501295194562600551,295010370201167567222087272,1393941473904152009786614519242281111494250,3050435380791761079494198992491,1393962083591568815777458514847125894569582,309521760131528181208063599,284125314881608709078589040,24014927624686742370886763183382130,37488323902894565236340,3723878398533872664338930376310,37783490022612004642425,1677080336669519868840032482451762591702656,67797524626382444011397843746247810690,1393965406418218886467897784967876902100612,170161711646023070557388099537879146118,1393965406093621104646956793847127337574028,24015373314535170207209913720807064,1017780982646754173658777453354782547670562272138403491,291385954213784485354708650,766340586760210183794330106640944651758816745527942830,24989077542822274594695097619357364,85080409377227021309897261786757996228,34978125583382422363864,1393956766273759204957912575816867914686177,421300192131413668030339727449465531828661830020131927404955213765,1248238598009453573323797126425029501496642049420173264,28272977346289863418285791339636601591441593364417614939702762211323584474,2515720254193576504247218118620,2515749270922382751744367763423,11419364617353173773121954289059921130851901408,307088411101201899805122530,3723869935315049428403235823587,34388009943404070903780,162184964348604985494857252019271507941,4120010747886371116370955575270,10884026937243897532069148304843139424945577963,4129996470580730654974421147629,3424324640835737859344979043295056340675677834791522236504010600128503,51428246226543767427056767578358103995234506551700686668275711]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 48228948637292668779123186855380234283817127583354415896538771258729778394979452696980606749287046141755047102070173604859984430852067762962221984057928381318191613018949392443285590340749042156609528472206064990085409759901266249612943002970270909505816728658974244074725649197866203505874413204584251280161073422957042679359080863699250340867941410959464319689464580167277073560256958740684740517699385064939842586951239813450605554281771657217104346449186002416104884183676825511643460262788517497715253575562235584292308836758555114614043793542986646273040265799570421107003480081147723486000739933741938062704175328089954085270187540863940499036569028188788366617494540961437476781793150628383868695772809139183060306442532248141080296489481690180372093920901635392033120679343174473422567862339964024268579885384398838499571946146021282263058711829403605467218235655487502471567532387966784246767798003938903179836692151722388291481606358152006222283537958003569929410670499475377795336202390094914940247354718779440172089387907653035414036392979415631822882280326897574613776612056454069003115120078066585662430636636696881143712191085185974942308246733367806223609383435798503996994490483572421306071124899858440951270427147800425126476187760560837360189640713097682832589244544169084072751319048189127221302540350534674281702072706475416243820760992730452877383168467181117563793579747739391343111636418155750155213244577494250266395544557962920620008459118013919046566817094020849433319367989217360436041839618826722161170509098123483166316022615546380502662493091850018500708673645808976269998392123418663220644167999401640460456614658322950963702688718733442841847837318666915521690861645108287331087469309269830203272869550883822126617369133200486323864537565513118415766946496642813838418421734587052846879426597424054355116156192509591853185332816917148301288539149226241732574658429053454795316585192914866194177778291974843745377887893698514876606854491028816691056563523281835089473657705894623791928521130359564381535538529008012986667076048851095421026914770665030890627281837877638991843922856598331399778028094668342023898367984602927259074714403742092772594521150994460962155615352395887984951020949622793514465114579496759274249759364555207426510548289976601672264268042307186630513863947095314394338240040732761376929564952417506753140856226019189439305676691722262064476020186546362635823029870934702989068468176884738282405055041737223071717808683981049993658713885182106019716254230625268709092697297767328144796926650795468686869959390666822602286227070951042021323469612316933293242969693678786029770560811826533584708981987504029242423623788800000897822117514904920090092668250791968047385143091636862823520275939184805509660400757760255122210050883619808832805689132204100673034987718576487812563846804851069441515412171492541722371111740332562540978690523514172248319697154517755829997521724883289896484588190948986202313455972371157272959099247947636932018584172132501705912764375703655359505249613848)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3723878398533602450560311926834,28272977296920910024635065742249340084883348478514973235386524536501346567,307104349142302925967630600,231612230016376094520026844781092772090950803537385280346595461463267871728057,231612230569086267791925721524972024743486491999165309891399046952511735767546,28272977366042547632941905095251090505609310999035130826987002661367947775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8160990409765777376551958804297543408836545042831322404839024046878246217627576909953757650958125758499211843673108143399700858730661136953219135861464933120394883239751499512146733276074266549662456183739772152503026462247089285101578834046004172756251675794849457750954132256977474294176303947961510686234387306441972606456045484362208524210930867058988236596291298276281513081939741250325755187579963493670721597633086733186909063370348420239190448310337867656582893305804193081797199032312420564868217072596836430369179490950052946340856971500462241620243550427037143233661076986483095654806307072629806131211058829836653051256585571838769849094425863462226842516759220681781121958061182623825601895257514227511326899754929671001659501497819823020429238323630131124108347861184879023351963272351064598708669433763364892964948401299500567008946645786959708834788928971014460971563622511361895436217246846599190774202109053824149206358357512535323137400957987360231724431026020056044621875607371290861750689893019514455914751461088946649506797717447817631209044680786084378658274705758438934047424264267391192099448879314220184196393837678358456645200417127359708095262853734311471549260220131676546879594584442630547743688723398412099681853682655728422666453860991863506368349029723061444946072716266280827764703869378820230058352177899227673977330802575961399303849207006979997201585908651776236495637273491120766174792751499334006126917362817103379299483169031776108826103632849421578871476352817240407511516105346958634724021109729096724171735647660090668794403982511829854691284779114447086263129877348871549262625394560360717966568432664213218625301478282346068521860911252410571149949729040721315999521863607060822994548058263168934535482564997340068599914900812366930378833259427819427604469749712235871470824436201146104742359823278983939040919411362021866375658820264199575935997115689133760577409574752134262418655364139788308676194648853629245309598108794263631289283924438050459487212428767513009751531719502911487833413667303077111273329966482761961568774255640496942333860780366847368419682004597694038189015314260208876074427103493262710764770562624815077246743459247265337743168891376044534550454230954566322214932791818271527863326364849722092685745416091938634611719898135544961926333692679748674940045981543220198132362980698716639910730070820156126748637288339045761551403383702228610942916697462774629588226497220686824193605159160877338481750331821835610759744284417969151237331075569754511097907790288779827276583360852950311995910471101111030694809697753137512231414426476752612070228655995355032528067074889399509038412618292713544397469040727648436321772477410570985433467056203550044340267313649534660044476121547467448995400340404754862908002650465072812664709017677098674297612)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28272977296920909975589214450816988780631777008435687394216618564248314528,3169263123504034417097611059874,270830671523630291931275942,2535609513438380711118757667495,24988770503469386293974805406065321,308312391481989175639515821,10142324010852117916111627854062258,411053226980487224038826677,76513321654,85080734133465167279417053318921102140,92085665628290556135670467947839041206392080737089,3050424500459348492647939056451,36602663981589582619461,362693684952237913229599559,3882326258719940343936451814217,35422018535405181608779,30698553024673011180375,3050406367162404153155515982680,37635663597914204382048,309522350157142350796530529,270824768637645866464060258,37488324131594596033382,307104349412525485645636456,2505892904176652344478271349609,1393965406986096644813776554285277856375659,170160088944291875859718429443830293356,307089591747032948176331629,307098446184188333862724462,20771495232457503242348195605095280,37635645810052944601969,35421856282648058962802,170161873905297483542840071509698650996,170160738030931297410664452719558501239,35569556421802632586104,170154327907976842217299535903843918713,308303831273890294772245370,276876482798848542256014203,264782501767774642820326268,1393956766030518855815367712832103898653565,1238086335986419210539542815614,459410555597586292834476927,372357417537512892522472320,2535609513881102575493447623553,272040041236183747312165762,309522645611327484350407555,309522645611279105838261124,309522645521233511772431237,459410555597559907776635782,459410703171527889005486985,170161387038308710064694610259307373450,308311652477198167364379533,170161387127440392893241990052044317586,264782796915679820830974867,454574999820965605759787924,305891440501511969968038805,10142403264408715382376749642064790,3050430545678850495533756326807,2971186667866548685143282328472,24989127030200700483504968248894361,2812711000024906160495431033754,4129922732009214690340228735899,11419337383464976495576069130696902772505944988,2812711000024906160493820421021,10142403258360396773352673907614622,24015492193048044501874462109606815,10142324032618538864017868066005920,10385792154261403704605976006796193,33831970449157917228006705197622178,93546855044316263777540986589793457496372941366179,33832327020622881016240913838646180,33832128924828120053757393903428517,11419293828651482029875557041447324085168874406,10385831800987052239343518724268967,10385831800987052239343518724793256,15091123008167146522075523541246889,24015492190628864643006710911542186,85080409585220290722954977637754512299,10142205168611741242949953351459756,249923746626636680276808656936198349741,252582202588480234453816423091140699054,85080734143368688774363780433075676079,166172810535768285987940306368754328496,115652977957319088488649421132820259761,85080734004719403193737504735049458610,83083646350101410149633312073175147443,93547211899794918944021011882295329964848607634356,57163132643667681455728475384666268597,61151628056164430698994070552520238008,169496854308714830139764693340192056249,696978714186309728532488657483610155033530,6277841132824935272919821941203260349258035612090722132923,1248182324174529051580930222212465619796093981994132412,309522350373304132961739709,5397422868256819611862672924888558211942720446,305892915610443749014709183,9817716325513814121018066689893313,28272963879486593398108308438674266375214353048488596923237102428699403203,20203577843105996864890802501657544,211586961295173613380838345,276871612173769171545465802,696981374102595161235098419262841076458448,5709453598047630196519314090189965456724239313,766338759793916995195297557597443833238871961430107093,5709671416650406791040807536877809832194745302,170161711606399317893843128895785378779,766336932560020284134720964270061524372066324576969692,766338759793900659646788673574433895039959389068567517,2337478649939951478593531978718,305886274782577213576651744,85077488393296385530404268844738585570,1034579369467819038841053241083052052128739,6277850107906088496226927379927478097286782506981285143524,2337514925536680037839022498791,2228535088418015971499210843113,2387032521352242677289356567530,15543226261354405258885346766140623174790948091782179332424253017058891898859327235065,35130401162713955124696290303714298,101210039291,309522350283243140362937340,2535602256193645803446979044349,11419359170842271994150201006717908230195618815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 584082828147067941013526759903986305128817564316880093101279500666489260080609735543019832371911043644931849222256480558127469577045882831766121178291067124414398428040841130261562305105533656453416659982674550095066469355777060238749112800342123167961945414756774797033030642611085926760351584149213197490088240415009893147388914132392282392041112667274488062566536077581605202513254081052997789367553188444093031152912706743741361825472644229798567761711594754973716304429941911963863568305710656590823464655012292452418534373009617852334320482873169848673146995227136392779442362686750428964976820832160756447142452216752659891457534524331730446013669951547394919474149148526780938526011760256222770472185747166603466377895022391950330257170528184955087753101540260390507904580440459125545614863517109291903206652703185870659549718216728188785237967581876396263836158988928475824955522792400693216494209435553766361250751851213722494469384422711296259008479986573073541998596294832649681102839971541153627399888837331123745925776816599879032187050990253597606088716881088499779881628947407930843174110179717097338879992928480205820869745697588376778164464534847442008143735891670204072792170299363670329362333966985646102806299453140625394736153450799738250856615514780810896904775452155679801693266202530960273902622851597073312837605618810351695342929011202697832561238498043146431748582404640423460289889190534848764539445622453525572394583531214935706677777979742981005840085156762500398005020339126851347374669980233476166604876131591472057290741851086447068296779896105147775325988098328201970449501618236514858699128547152025305025817340396596373899449147935315948423986276748701420136383111624416222027701806808520614897737109057627594300847817803551742018700393357591974449300704827372034768831311001924702512879680031762234278447251729692698921881445284588307042114379997926111276811201141156450555544067443075220530532881957260047527985470536720466880545686352945761263958223591882169654802599399788714241530200312086647284238804200823368103538429611745930104794221042698868670046759866581627079721028048507311622492233318708684835715895172880413826680051158244749724599165653909939396688814113540928583401466029621276441327364446325607254609147820984407297941662139827110865274524331312449286649246570081399797640993120537109894598793520450270902064523051836749370933160980487989971504206466232353580824011537008011062394127969465577188468140829041832797935714041774126529013280603505469475905461534240168495376005771735614087419192304737267788288415896826334054940828635287131421169957886523606163674132807621823638344374909163587428932906877983399665478014966778067399719908639236091609365092743540907524230860003217375167265874414092814416934237449816060069566352030111454836619922474783388622679485508628093498336638523656202736777928100751105922359823419642085088766523231941746553896709657133987732121684573051616851456193198718630749808247016776866085717224654211627944452322072603638459304570863858668873079720680921897593726632017928952338714447279788137086324999272029701023746608990350903246727469980967203042942862572438204861422658795067782585054411778653882768129442248475143931862059166496826297090138293746851941490632660249107562726293680153552327958956097421904)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [231612120100754164279094979447865366324944845960731343728306261719863197082626,2505892904176598281485359752196,2535607094701207700931704890374,2535607095586705494857716999175,170161711606389639846458345326949147656,231612120114247308278483914389090359413500098499367551668060513814572128183305,305886274782577214113621002,51426603166810632663684918059628539397764584329217516040528908,2535609513881102575485661979661,504140810923327572298605582,2060180080992452322434877006864,279289906552890390252823598,1743228743095197694121862145090,3451185856626773951290099130234216951337074536161538882368924964070480,11419337388782131857710529543286092886563333201,37488107697126567355477,37488324114002409989210,85080409535653122602621742087069279379,284121477454383237738669462,37488252056408372061591,28272586346429247967698218076725329844965623513202933251426785499850483183,170159764396024027646648339547236836848,35420847241015636305393,2535592584787124932802786141682,93547211872565017619216513223808965407117498099189,3451243450491655393139542255350910916974494012493417011124573840352758,3451243450491655393139542255350910916974494012493417011124573840352759,51427387792551646207081646295815895915581194989832448804562425,272038565226472660842096122,3451243450491655393139542255350910916974494012493417011124573840352763,2505874764828293120124231493117,3451243450491655393139542255350910916974494012493417011124573840352766,93546632015073577375001108385213734916575383496191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 41223941415792194172949354306780853887064856270569375787745236896552950643156549814964850792593854569804963575809796426378493948490410943456915417978561227499520054736421343689857899937165011741391485482257316353160092897416154507755024370419633180606665835998397288879051901162750108109328849440412854588965357409331307477594372137368506250723988819000001053748109364483410566815589844709305636949100280202841297086816944059458646499067734409526854528804907727201725700515319858248993763386254988903769828535188266996847203923993116954340133858390117828393802248189658326535881385992637282772279019892974939171619891806135176462694596409326265380918486516108637223797030638612575375646839785586303473696266350115850983796680285448673534291205640540569645305029850360656125058485757281818695447636427671204723414010115000082276930621595888978940031886430821987743752355956748816879297993311822319881978317154154448832567855337720911853150562645950622202991724316288340898027231646752195147617460064439519753820349449123173543940440406292439715057664766036469081566320390462398397244647527041259438135906059376066935030218799800896958623398985194231640997412010228624006556655732242728213679116189105953362865115836722102275921281173350820892300474134668925497330220176223840099634281851679153359112379667225762909212974832029313196491479389905590999201096692292237966835881671763415988516233142812397545552016702331125563223856341179532121048768961171075060872279589871788762305659796107335583276870707728264025528408838002302627137430836051545402430109638246999043902398318942635416888346503534871283756106163311933101838642560725330125913258701311455346405577301373457724211494867609730098122721478490110406007571553447284456031087209169758634082694042260143810714525836594869974913283671361195786155896866251178922381290899015589825577953301524704151272980963078787424758631173015941944024307488628037299871326208762273289719398862542009734723957224767511472222628786586005334779788752348982432662624440048307406345210847498878826865127021855828919263059046529481212026311373362750239654746041550651870361086200153181688664581581387393837707548091641433363344584408130655468910248450820882560389145805263612128519440941468002424939588116439729312877150248160141346182464800408478261918415374368628132669087361813836357565508041349362268463181532645132274660349839004754557905453268983496669190954625709005678114940973811007684354931768630092189173913613506361088161256704824971615012060102853810996192189387286993632217258546908621910449506701503664699046309392026791747231278912794345731945114659312149731322307896722794292612223717698841984665093622015082271067497062184721969452658715432847243921885199086843367022162523358197398791007913290853541134645313949127021122146857855719987973748393412687876851903905729537310756059794049572856383016179375287388308139031945159854102592144220424245528671963921491629412325804375439369321135752430209185936667388470714556178435678437318345352)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11419266603402536300659314988429180102579561984,93546988805216024656424336830628775170875795940872,2535607095586795531661597353481,2525695107773648283055474550282,1393964741236155062737908261610191815321100,308311653576219420471174670,2287939287703819239665168754202,37340209683300512245276,11419370057883847387745997347593406631760340510,696978714916476429529413804364936370365987,299849025319003227543578148,36602663981590121457190,93546810366580680044758380446646898585553338082857,3763488851832612035582506214955,24340129601038762897482166049318444,309522645611292308568745517,4169484819863274087598871455278,309522350535486500937541168,85080409565397534058733907458948474420,309522645737445878182716982,11419337383465138784563459286909420948095215159,160191284663678515975019082395018634812,631635859755516942799583328910709858903613,2386996251363792715008245802558,309522645737434879845344831,3050424501787622185336264336961,37488252056408373110343,37488252021223999972942,25680461966938727556688,35421784130494945863250,2258198499187486286597552514643,3179184777706134175465432163924,169496854209695344951338908558585833047,275666374063410497268655704,275668145167014355499394649,35420883269812655269467,307092838319823579690804828,307100808394204299137099357,93546185891267284186376553320969660306661568128606,696978713942881184696612296037158119319135,291385954105731089848116836,2535609513290770771524779255398,2535592584787088904016773523047,1393964741236224397057565962387144323081833,423142632894712304760727146,309522350535486504961484395,10304702135968403590512628642653805,766338758455589131131416630058087290276654796091663985,2535609513438434796092506744435,3050424501049698372592063325813,305885831898583260891948662,3451189147836927515678282219154107047412442956317923551195271411377790,85075865751010491087161078162454324864,170161873954757046342845516806560786050,2535607095586705494845100041859,11419370059878419647165619247522841703128737418,85080734143383198392956350007671039627,2525667294065379293337391310512,2535609513881012419926204786470,5709671416650406860326762782375785192223582017,18599518476948642483338686373345572243207268165,305893801648711407458756426,1238086333625235969100424718156,309522350535453511024813925,51426725787409278410690605265972640787615904315130898544961383,1393962082374505397314586892903900501485419,30830500685095895032000235791361900,309521760167611957567563630,309522645521213707139393391,3723878398533368230394339829616,309522350535468914121025394,2812866950717532497529962637171,3763488853161210035821708486516,231612119992907795592066955055305674084725438701691005135349122572278936479612,9817646992406181923368472708720510,4278471909355921905637562001280,309522350535444721643169680,231611678065387978949363708939828472158702351305381846906071259762151446128538,231605383093061100931842120692814887751584752661731492451197739569280721463199,231611677620532402489170121334689536842558278845793850938217927655876154730420,231610683769068339081963476898809935470805318002897914916347634897712746702843,6277859095045790067680223435268474262876622677896595875839]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 120321099168355529025851511291938904427375911743511540348847512573339064746039479253316813873106647714356764535526489514469298030794420424441516041357014771425456349063881105223077063141226149009811799566755518575046835038295738678147989211423177834377675698565374451662826698876210417093274440695068839710309060468540626313252017808008352576587741424059330105654093533607033972257835637322609217303483045141529398546995498538558365184720403007637706247853209129290342842073139889013633740602417820882100108714503232223327641870764260487535452460822073463962596955386719112129122234809021171181339621372576958322637983208383787151185404183691742899335313707145291898795072623686925373211471827323491028782745073298331763194709308355063782030731514767224179726203236272185352430741776538574114145284255339514713495200061326524643793743269119350083868719939681692667178903437858385436024318882801675110384159296721721713402804990266637694072101941501372985665141138583095803054873228946222651917374571844200358489045151201902425854156030790069266731760211895356480481300956581296707935123033561265982729521456646349372102831115581658838020308663287656765316425390588176451906988415079815873357986353398416045884596574914124969607588239439247439466159670583401071688109114229853005790441794464662776462432801063370882007864179779364416030278275116752782808441023949847820994526972511249639687868084424975601461119496464184452561994660380280205976012397811693855602171181378926419065359996795581905465465571475530948538335986402448158797350856467768859314501526079722645386933486838763817381050817405162981970630024979749822047999099197293058480335189050458575705197457572772269249923167512653146338891865464526219234372758487867540993189627253775004238250312622134437462238422344358972313379081441175265038941018109118505962341763336768013863753962292114590482226256618866400605810781664273004079903823509450090942427344919375097430062343613402922136011897066784729559490478129518746388604777122435129574733114894713532797355036010469556099183234911250929196151119686042198027230047749455940579218915720881965076173536021655280596622084504099056173562874603156826250560575832188446259058602354621980077291049845817992719866710909179253888523716411109416035851434455542471616263820400067434301441969109877938683506810880127887139915863093487522334911747121417661473495438617803798439552454805106109736973853967048815700777414917175068234010140348646502250316261196212452287499059860260369770369571092081500870668712558402836493352459483065354487347344440673185093669620919723222578837357466015203218130942625347324706100444607967903906549127076711656199035520818182230311929766706022322881441032810256339641634140683066720886602613714539653516376346621578364554150953927088347617960861179449359506316329479916211186888437760969880643188657191088173398220380867772902884814749998083653870550274903063842637541516173681112757787370434189414531385191623973597267627158635194268006073314075941909103646686418576167945868666625750859376414516331426040023290236029652660742303635178944486331042926838545696006107140433935274303078649143916924866744759617418515799325036056)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [309522350535468915193948231,309522645665370679878854763,6277676487720859104767254110530621455324304083031354091797,93547479530518696351275351918785457466759720675606,2535602259293131190792571595031,2535609513881156653861535983896,24015403004544226639022612706076954,24015492190628864643013307981310236,170161711745018374424327570820232358174,1393966071032196985185456568560914993490207,11419337390112333448800729673785314221013838114,93547390278503342021307920322364649386581910333744,3050406366572054293003138378034,2525699946428766116524559083828,93547390153288735590373063805730939632970884688184,3050406367162404153156858849593,19797969280835569518415182232168762,87698573541275432341170616571976197683294118390080,1285057764739137986846318266861391209179457,85080409377227021309897257387905952078,85078462147038647871397899326131710314,224881454268557395223292316,3451289535869249020205028667394103468483159863517897506891721817893337,231612229760246728154751839495502039239624625838603440154838768290664847157735,15542774155660136766125266749843647069428708977010086468523393197956769783368953047529,421300394028637916586077776228896222237515837644823608217603844603,1043074330483053510632412374716051829345000946452743321150052916751487412794694209154325588479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 104692035462754159737890307972480651487987472203567289318971063484066230974059697749009342581421191152686273277488056567528352932740017065960968567738463629913115488266202414017953814323030104228294281124157478003903517661340887871914818096007053018205836135783856203970458380075578842566433166428384407583327880455011270358853319799925146167926957749503626225026469206341929156429613459482657360164512151804392537808513137643363537704602149383438650733052340774460269368147596217703220996152736699893983106845743386413898902973497569331826210634120015100555896806250992618037182047245619395786850150767995489386631276060751921981011088288403207423260878633235225048902438458034953252412375943660074969204006260767585197662082266535846823098247956459924732732662660456521644656695863202516990497290823680777329821740077284284202351708095144982554875799641009978048659188831188087682294881353715243997940233068249963450070523555064493165031281369217166793608564663160368395669886077165619277070791538984608493563630767005611912540190111774092169383270932447028378968386076704091023063882335536119865093513264344498042888970912526145115995370985662841388565094082934018526397389216520388541997144453635230885042877514362320338604891718845141008199294880209849436124724302144475919554215429945185194706526961749656429403467548146329389455397364186101067060136406342660857689280195454232295137534030949739426933120067266399171354960102224139955859713778677695808187077943281749802208682927838387445637143410176823217765675287086041125007715809048619629661018748382945635619901032773015603854930463284872390444868563149673483741679372300437555076425178553212209352224818358664663640229038016163060231039148718939458323036022866477368775181648112035560159731293980887573091625472355370647579003139876392132350176010370335728942826889267372816060003567205760661089133852668342602711984659483391527488882702014371667112130283222419415264265549059255126672283556307517792789144530946826093358585728907197105819536592824788196221890696205223676680475820902858460870525921297059075473750944806559934866025958075005987491990867985983266199928899263854055427793614183400305271029283477466676143950552379280696255504229879655353453257005871283637743905225603084575418509938817299070570148451121099336648887190082245730581538186954055247784521856089770561567105800919241031911874685820412524615314827339371188178180231795018842373362647039996813600699144494533236631139105692379995805311317529258089257388473464303438044947968852142953984797514507826229318986818411340994068256845833073942754038600393322528366158271077759600626915980852051708065593812186327916451905454827474883608794717974458589638843043646767520033726416221764610932702697057003759543434886659615964508218302549910921371788771937676977547305358199372595559627230980043637232961322950079322477102388712925600294230027426388306289966773280367897645098521413911181491823221715941100416150945301278244104735699256036)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [231612230205095721190081371235344057400511506406779071805834654664693652138508,28272977319957973778086104887126960131898377246921273413798175619322653198,15543233656665835163160552900469835908629238988055117145947174422694983893908036954641,3723878398533872686337485449748,2535609513881102575481635449365,309522645737417289002297883,93546988837893101090436385940531043475907506055710,3050387024349236269293706848804,4558194811560864297,231605383093061100931842129666434405745443905697400968471936936696030391642748,2525695107773648283055474649725,28272963864676046967032997309209692752981259804644617861501292092817582718,1393964741723061648667091966987855625693823,11419337383464976376732616433480781753015315073,34683914569881133918850,3050356800613450073412544408195,27585226001109221282500412292344452,295010370147117773816507014,473917517606792294112373383,25070177490018751505058565048183432,12549966893952341645019211824079397655033914121397532846684127231369909623602338534843502798449289,153191099588369945920623857693559789399093275752081553634233847803878878283429134272244455,2535602256193555731454431832864,307088411101245885639863073,93547211872572329428046989493978625025541169457958,20771713137713254626872941652388655,11419370053895838366797712937086095273088199486,51428270746474249184475270643881359034329827539231005562612573,28272963858085190333299473286974688731830535278290723635831700911463246700,1393965407391744840514915533138221965487052,1393964742372098755983945564669355742702541,231612230582627133632526374750834672287938930959638525131331972746050704157665,1393966072005812075743332297034906319170534,83315049791256833239091925688984699147215552424937,26043881727983903277318524911266795,2535609513438380746310645951468,1393964741236155062738203409515371168213998,1393964741236155015576814788811762477509615,11419370061872180481549626471484322783428324346,573444381059176055508530200892533358257799269521138053255394624593700873009967687875665483940879273241599]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 119288599088007363191576644673374130194141084774371712573625820422020274545089165275446778947831155486835784272942140049685883208013072969699572004400167430083216219202323343757385272008444045569720010070867501811040042628448504181063342687235988649095257992466568992237805604833218502732796342694760068580948699915590220977361863588457649143390727681359608179865092027740802146082085726761215189683913395298930645612653196942264147035585303518574659368886999397185890625210017743682823636754612462447094533845746596474772740632272543000338480753018745041793582115698112237591670181085260750335880417535036670133454047054275874102866690287095339244589754692990415800479608431502432028085855372997447069012293067019469440465925074580836924834734453760167333635165040293976560244746056099733402357274629601105160369801629071997891743081610410802533467005503929210259190424817295786462785583925813010377012832831275684959990360728963729224256560445050177255090786624174127238411046269802025843290173004913054990373228072663750981826125294010081379419199483176477713641266324950795567420220795651506503803828048836050144024225835228735873652021397565754033643411652957660168986687545043401907248402490304599260250769084243107735910178066637159194279769699617936256898229804553387156111825278292040710786303347672306689589923775247317271943297194691039898256137450225525669704929823034707365620240445239214434573080083983203092852268304164889853371184142207829597341413458148477847369601087137473791068880009697702699088981027355850903388896956253021808591354746855311845871165136463179141333680637039570969545852911079765276063329093670287748530491822643108366868891015024113072959498112748512012783749769988629257919523407103331540929995294425160031376777693182300881020918878035354863024302948405119165587051329871789613267339726563224604038452610036555998480706479050440359678583047359030104329776836026100191575715160080236791883551151447425546874368175059814434019540359217590406532264236393646935088178451910824369950875108772040509122592476361703542689813456928172639461976240606951520411360321810122329031253470184337038662013963027745837567059713910067477116261706525484793760138606317608823962609372410893853045898612684649164190833872948886749695414618943510104890842207717663846752892621120476193019205711583108630044776939315131350685173682779140350233037650696089594043489562225015050811893528977946701195984767532045747810701227142272346008493310120406816309942794729410049693260892736281405411612376681758273842946376721861710297835385349045926997351282638213971789971615620449066662120368553278385716386024941513280749937302306661430367584397639679777472694706257137907076741312056398669217073685947301240875519312616072930788609361115799894007479756377723520580589410219154618921510362821894412912347887559516677843295431721970333608983963561005743538861858423335175605807644907525814339893236450081839793425707616610467238333372458581689961603829812577902579616604846748439518251525207300589665492811259552860356)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766338759883087301570630386632221965689361303416319052,11419370059213156503267011863202375690679462989,3723878398533530359980925168774,28042221911050895469704,1393964741723061648652186493373140042493065,1393964742372098760820829434748589852830859,22717170368644487329777069427567756,15542774155660136766125261526436727893651266045447030034622881650055327315286783306893,43401632217765897637525040758842281720322291464829545500649190821736885390,45058051340995632946509382167617575951795790356082208078856698576495357071,43732916042411844699321909042060387064925177433425493860265493925525892240,44285055750155089802316689511042549101121266151199124784678495863429835921,42959920451571301555129216385485360214250653228542410566087291212460371090,43401632217765897637525040760671089843207524202761315305617692762783526035,45168479282544281967108338259585200236149775361705164458770797023029505172,43843343983960493719920865134028011349279162439048450240179592372060040341,369115556585436225097804858724066340977501395510618549362524868282061694086294,3031252380862857514354817243614097414360356251475033512701982752567206505515003031,43401632217765897637525040761518605283006991870050017484019777562785787032,15542774155660136766125262330003829739223322340693913333145487531624706530158884039833,45168479282544281967108338261190864784132100832633735935797204824799521946,3031252380862857514354817243614097415966020796799146371060357469167594623176223900,231605383093061100931842003946966856493801542507048755065695586128904442752157,15542774155660136766125262330298104804588146029260619782744604954278367714496072592542,102809328795257582755997383262858479518161493932699871451047606510379706087498711469100898515478064291,127326405883167840388098180275795028701946900463369886789214614679420113998378778962898084,35420342837857370811558,11419255666508745054129153708381395995538762919,9817805463238320359483404221983913,2208736510122649265711853350059,696978715322085013565819142712830771113132,275660766541468859901914285,33102090922442304257551995165158574,61151384419650298246720495578549464240,93547479192922694341307000571994290140566999772337,1916702915783829464412121803398435084119219,421299991877156352002910871603686495486212084908397876460034895028,631625222361400860412625312357990850505910,696978715322273227601225777172449145662648,45168479282544281967108338259585200236149775361717254749984618042802515136,1393956765543592470111212035664119733136577,229719372543494804548070596,33059159596418252844230,85077488393296385825606217219619859655,696941492232277949033013959748589122792648,31732093114755835899081,411052931922660649335401674,2416724952245188803124070231244,102809328795257582755997383262858425590037422747977526890184591211023315216042228891248491052035878093,11419370061871612554255536573779571624969186512,4040782583748739252703300103378,10385792160306032874743317551557844,213351479115639299944514897552012356826,5351970701167052456045027482181153729160054008672906523459423702297823,1393964742534377855569822716789947182591201,2535609509748563508813944892644,93547479546856902099097411681517064475282538999019,28272896440117972326166720886081699069018672348133258173369311127650872558,11348474186246829723672012114197233642967096786823819639762741569192944780000813648823592274832627,22433835009961551113463,309522350427382523064331513,10280480668286374682474501260977656204615550879683678020129962077843683072101626239655369647533308,19148892559434359068941996992376061,93546631987847664302061749405081411755731282799875,309522645611279106643569924,28272990834489313292557263465392821971177962237445776928599250496436219146,1851221156783989188807646457891859437595917,6277865076240571958194630854028586244377707404962855365902,11419266600079060355953503927473778603966835983,93547256435929830500653738066815934851136039398673,1662410355061550520979207493121615121279014056100692273965846802761986910723166455336748887316,85080409535653122602621742085994851607,75109576449606548619117637523169553688,1043087760396294837160307943550444419837672414552717013653687290104311465204413655517781470493,308310915688428876219198750,1733325222781022755906717396256,28272788618431853952226511435350890198585769996370750372222550995513552181,6277766285304772282208897263337185303043878405385607392569,25962752079892577376412467714370874,766340951689386813889553489191440705514584622176644420,257532193477002053305347397,31436620943808122170694,302264663042668083249229127,92085308456968711621628242571290739885120397684065,231612009551412223895669923891575872126403961823056663378258880519955244920175,1254941487827926596981750642225642598324473960533108382618526979731981652467230678432190967152,1254941487827926596981750642271718734994377829777198539192602833033679395836601422576858836338,28272788546027644610397590158447635209995372973420532547633402000987401591,754330691791814218251819495084514460463514874708667791,421287737650456809471128257062120912579238425613537843787590446480,85080734133488140559410610212701121948,696978714185953157066639443543866603253156,573443560406261503960163017250737353438170068545509617985358543914108423881953001399748479364641181314496,2582563898901730735038153600680849256122233302799351698188742301286979490720017678499061727859529675192744706184886103500,4120015584327681397053608734157,173312351038679127735582853703284902440324775594332206669662810331903323248243914995007988147221447980596870529608542407313239551]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14133795954232141458122112979742421656499681251709111355670227206667795000843747494428017885192008180814579225520832940861590118180093168764470591272357707321132882963991912811890333352327680405546694367309508198957032358896417216414569277952677400999548609670388675214177273822418019676112536899157762483595994387672441298594723432124315791967386910272149001705968956275062333553499519291893473519796039231469751074751168775368081163537253084399030895407584823976502331091844106726852616162913925116248254956244563222909119365305573791110413575603182520750820806545153870999390941314046709026729666066799710406114791070742449357688516338098148560642155305909115760428849314046749787059602478505042300164906050688239864615438690360225224742386908140153388872033242282405867149310811287265659776694257955961787809610839698582383946858560042740037389046695637194383129353838730211137385877318528573396385164863836891195053213323857962959159125982143807904178419229159199962064627015352352704837027493661224794525060071347053440014971290523760660263288918969571856831515502764072694837861369936315198036925990774672649667251825067353975279328698860825191396234479908738268185006048090812689452149206140709291589982129287131108489641036234076722602284628315532436173554871744939558857525616569610406095296453057363081863550082002136165762127282572329093277536146960692369291740502774558230722475325092945788320274137893904106913520016541731269512536353604496511570568128972692697180334232869921048652162512669071311354312376459977602295943917760072914846759119380352025015451709184672328148280661946910738936512825291396004375072508615408307849526383847131851119893800856624882479307837304838428538796551866773711451409149400248250754747963189705583743317301407740641031341961618691568978607803103417856103772490061061589395446017877031395261846157499669493902910460346358940257881056401608239728805483135568660423518203244687963695889069659077894279424126175764838140955066013594552703987898888900373620339099987654520666797760209859586912325737354668258136708546631182779162223541774305174521463690851964020751181595635219071788983608550768912328145761123292801222634433676315726362188775995678883110150741377755314548464935816500454750301442918374021224798605890080563416352154014879853992255255326068915462967067829009994358545910064679551404717461403778535814193791810682218883014544348566674947900916949102724024987382678753921741676318574639764242981621814100706595755720549540703212561691125986872781810690994302576342078926603036615617450378897934911315552977428414235198993990272083130847530833359943015905811186987242056800191514436286699382729455771349755975990782935226050816288122684455431403336564632612292648539033330841145587876273920639830330739552976124416042316372743396258911430830267601044300236310096455844152448490992559141745016596678654697845721979371529321260474803836694307114904684525589118646429972781214333101982961937818969905064459450963018100040286141957476749850613881766941597525196555953509774378964084382629636110198583495265684090457905542384012532383562183772641707785650769266218522945784422396020147051982479209975823435319906076909680399981479496)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3451281297096473780878511819642093120686161303969915285873178427960933,28272990837787555124171362862783653710978268143044876656401380445877350026,170159845505859030320684178491173482123,144901268014102835470890397018098183821,28558900509164714169729298610040465,1043057916994910948459300333285563158554476101411114333969343758914431991062381704191799111351,85080734004733909713259055522293526202,29856974723800044570495393638952635,229721734285345357396651709,615297650275176848706106083721024866922174,92082364508117464979352265586508441869072814878406,3763492480380868238555748085447,170161873984451891250598169956534955747,85080734054256347578266549797810122480,2535609513438434760912161189617,6277865080989738454230539230739534113919457433514925600502,231612340835309274051975511869233217491275370510150686688042168838244931645414,308312833789489383155118055,3179184781838457049551477845992,579274657343784501690655370805927760746330578144090486994442530795,1897368297448164190253318697856150692639874490676592139498222941620057470890061823]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 10391903656073141722750828145329984992739398593176217126075101724173363731780042000799821974277254593849478303872651396004138444723658089499406412777170567135208197245481682660094191269416805558717195895979438382824408040108645548659098403273268573684979196331622791891885932711933510141223791637067722419326466298156525338276623650004774287546182976288279493689751813700090908669904343473261533127804071126789444443055014993314605055595205136171259163945972473207097574542376388136136971612554822734752833169262393155888860272492210561532642877048099848155540646270313546599442220621486761278285601140179256803389365278937993766790402579396264417259255742694107936847594258415084636610843336901180913147966154743450847047476350972982320307783296866232281985077504315446814177942449307651455160768527463092281618088432077367170266565938565461045097175469068677216910665318050127534766318852076620113675994295393060197793271938153300795003040174504559599264618221542859360045156860935356438164282703754226238349344473008398671749736425901285415387246344123720768414234573888412315807113251028234143411727253936383318136757056955563116409444320443739466514769221231781954587513833362389534340605614977552721549649390780823210467073419492563330452429407099878065048800842984586028030604771331382257573657688232841453906315175712948406720530364582187183455044682753755512521761211233825845520785924460056806984002234440697935957013787355443971372605223710578981773720178492954505811741387903233391673254862137239126514124172857430703277528722231698805367351807159337907109670062849818094921156076523495847419154697975541550724835945263685395128446304716020246268624268961779426809025789802344693030966602958289025179824161251190444029103457921066309788380884566179397122871130288619146530671020440386679340760521182570382964710247003069463550165038113099387744593867361682166828633445533103935742910266948848355206772829803032362326157698235654017964512430096439157987521355884084671623400320449311792414043858015252922031618577249574214280392749873194873565700822225653814839424446822804570970915515661417943323855016417376653843979133301735749083403384588277055948217943671177773610277254130112202298465084781838426065256162938962638851941912648683190968387265292619674005395641237140261471575328172335215545793493646728262314524028396305881564179993263590390870530830973441299103758309357785609662455098383260623446664965723877047836989884796165913475714275463515497169468747839022639428033657034698205313616578804282109385118550725369706451266003006259153389570384531028383659188714843576306574823159505357660974832946218067871972817923749557503169029733741310958022617263546610651778388555690552448489529818362089909665911749601267986196260535922248432872472086722121786955074663933576873926316058209111844182865494010030508941698816211548647155343117190570313744)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [229721881895335532666105865,169496853754075380578985715725434171412,696981372966730681650517068007222308417557,85080733895756500629881883407323934749,696981374021574484513539423709198587572312,680645825918229661659851106907545137885275,85080734133499023252970383310095790173,37193103907133142904927,3763492480381246578311063056483,127328591696931588251741127297849601651385923882962851719738395700025693376285911563546727,153191099588369945920623857695970760528609641078397088895438860716761659218180892797382789,127326405883167840388098185215523042674637086286227825985557494060360298807264937387438229,23861218627862869775163443721373882538787662777544084288223244365344518075171623317658,85080734133499023252970383310096314528,24096770406034376672878052190072996,93544490887613597593448117802060930219910199226547,11329998217937416502098665463866632720809242804,93544580096046884711261493611765392287259181166773,4129919095048612679206235320502,10385831793732464303987615941832887,30830530399284500387288126004834491,766333278181293721223374732469431758463318745203585214,307092838319823579690807487,3451291170123817708114764749457192452473178555132727798773539360649431,1897367392379986803608074066935928675632470764581271944267902125999400274826801415,307092838319823579690807560,15543233627716708547447843364433854270641685961356873190834643683542308986682629599501,15543218806329286170974829147347844995048665048514125934214903648636134315303342354714,3451268133060015211230174579888627344970138302419498602006030517711131,3451268141898419659929297845578026525466484624003342167422382503801118,270826833519922070271471903,309521760167611957566517540,93547211872572329021913504371740180535500642955562,28272990834494135308283284476610366745394683647951154823120425997761818943,1897368297116705046973231565728435767067120673742459024474102998274768015952097604,11419293827322010496609293121531030486684250437,287123632921345231827787419304745283911,15543011306905372900326301431937164712461340121070440455501375271081256362145343254893,10170087241719881630393293741235660578641719662,209388625302675836484182051736561515459961186965996478572165948999896529924362913309733243,3486222926243858164775181660543,85080733895780679736624040538289254790,1535532163401129720856393534760135969649032,3763492480381156550302202999177,766338394284703179314033746200691848122493882255257998,28272869506507012102847140099132160341271377299155819423858980546062037396,766333278002964001494674247737851953368189601475965334,162183666145628870042725544627421131160,1532004245303121906819791781541548347773144147596385809564809403597979502486775314073417626009,1897311298298356538833650726299270765429507274609115055522006920322018884521767334,186766351242962945871931991230641746346,1393962083753828113162690456312500490842540,2535592584787088897419703759279,11419364604724777606801813263877716324464177597,12550178777523174660667734274388364064957596902013865563367844262057507496102956427892105572200898,374784418815867903013007811,170160737931887636657019356087839109572,15542774155660136766125266749941780669610520159394809047725206438178586739107002790341,93547211872572329022289858699849088165456239112647,680629206268005463859327876432843283771850,93547211872572329427938085831878839421237007725003,93547479530522018771871180157792559702800282137036,1393952112271952484405826920950060035912146,3451261551041957583868073623675383775758279942297224138914678648517075,2535609512109836822241314648533,12550178777523174660667734274388364064957547805279663430496694461245193124865997166296916461498840,309522645521220304209162713,4697656364987226895927174794868584225363157184695283202124340168152270898876713863171204313938875023031710188,3899634169095775992612561279138881090749193160388082542222849070061932777641878806411731711367758302880092070654985745306909167116237444882430679757140797895165,231605162291091318164165982556498861035553231588150310429850289994380120666623]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6795492542119950323331017026054162118508790791204630095060752476378623935566482966211542697267759750348874037620242252452229449811033598995914402073816100670938781575924987278898679872276630820357962538100314232882348216054674611223581861742600354152356134068240338605692940805758589606094627694264640551387179856115473012863847310393366561010767687205651016605479719382597892788956741862895161436498913210730524978926556373549646824529953256824098139656651355827414362401619031868379895763592836982700657941058221025421910613985648322679132067932959131864705879838853662997615139847592740858524266776070912739788522386296845117550182476081932374102833005679066645267643927467226596714376346823207496016404475824141551332419861609410544053613253923987175562586973427065973059904589996196791756870448155053765909900182524116472500261292818167834806914667755702220965914039179790883139048683569716447897424009924484758758702513319092720057417258298765238049806141395906755469023268000927374122231745077459943234770350665116583407915730279797812288232580671320735563163336115313508179488136869237204713272030551900976574627451248808471972119465291537653608917849849293107402400483487746738040913413158190314803304784127775207328955196428397329435515485754935057473966208059466611810240292930322477935385374460021650577463239951058396314766492652429084806919611891289337471587945923887445301205105456768869894007561008169953777696985390635373862448699078779388273389441898314570244175399344472042104725548550233857169537644837089005801998996878851665727738844723883278720194395650330197698384064300964033860559573759527687414666558237676219320057860486035865270109975488107620685987035045273560222741709864893030725121825585197917513288349899054234783621842131533591196342064370661494790911539176470699342854994207655675139610219603772969682565915800304884704175477534138296572185639316846362512813845260001462948856874395374157383619922245886964920887551613737742063321281671223116178326845788111291005097201836832569637993714326722373818721916756132518383462872659830606603277965617567971551168051143916527992902207400018846838612748796229760180588516662101066417994855326518186789255885788675437455229243268703005486301430482277806548060657572658377675868614641495624446274766659837725146008248396111847364269395228551809854024170571268308396905549018236088396270136623671953698876745850821185620071738510296724714123585866638263201913944522235312147078122327635398884713138502280301496385034591129128293534114434232602990762192759130539972889325381681152945509308803916627369701130556711096270794945038737455234860629549707696676595689822177618970836277662366653790566808611989275837804922135073847472328516776229511281423427505941129863723776718639854763708899131630553725696334482689601838413823433610130462119975908576793929339280959828184752172012913314722055736085370380006209410999028136174202888111583994508556222573081965292363577705938913120921490720673659054355079386441763851002318985567144790739435409134947225746879014188658905030060692231567425084869640641789834343002495463324609899205284006366188567282672)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20771683421107681580627747781259837,1715311618479520452478419367825911131105465025499041521618583843520697315439710602800759255619,127326405883167840388098185215523091765378034999984009452841854006104284219257794678960758,115655168576413034783484943278160130720,766340951912568520358166348206116730626655293378638522,1897311298298356538833650726299270765429507274609115055522006920195891703455101627,573444380491604846191558440861518114978018461525282306432986427082058785585103113305007137390980410290917,1393952108458443497214715511709197361984255,37486918606071883608838,28272896458218522456699986619035541415021138790563226019456697446414857017,2535609509748491325873968821056,231612340956629034054153390945965937614942733551836226648761794183546251686721,421299991117038563733429997857946370019658729833503271856968217411,421299991999755995272181980272354257658236819597897006234723070788,421299991705516851425931319467551628445377456343099094775471452997,421299991852636423349056649869952943051807137970498050505097261894,309522350517430324744303431,309522645665370691153441608,3050351964467305641938741146441,308307963849053923833492298,28272963879483379129700931996455634711292831772804401510852321564026647371,305891440447448977056445260,459410260233429169751372621,425564321925098646422991694,11419293828651887569087803138092011594498650959,11419310156886721759817423929501950223973069648,10385792149422011077337120007402321,2971207226689175993126226375506,11419370061871206767358579621743469493151839059,15416433952269241792575318232871764,3451289535065681870471894051555578004770967755540121640037229800633173,10385831787685473950608843332301654,93547211845347081537131886103677651270413280064343,83086648750906405623569585353197794136,80427868003040392827946692569474052953,10142403264407387126731452154262362,10142165521884764038231549381882715,35049241881443711800614141754651484,22798626846204369433636498041353054,71786750255154611560057517348058444639,28272141490852185172344009969047168670098132980086976180982213348545475424,83086648671658893655237433166733816673,680645826567266807663659079829286663762786,1385311790313333706502931166260804732542063183418836014997084210152140107432544096921449608035,170161387077944558627948140871947105125,92085665628263964516614610411777046320772467700583,11419337390110467368069897630073201619988362089,11419255703731834910728215851584219161871233899,10142165511004284087705512737911660,80427868072389214134670140700502045550,85080409535702689151539771040641495919,85080409446527484403136395643775136624,3120133657793340630593628462194782727268112909519241687871634269020931007531135858,28272141490852185172344007411419265229392930978530611029530896592623842164,307092838319823579690808213,37486918606071883608982,1393962083753917238800890950711578035237838,231612230353375427859409893104283383331313416114634262280813508210088200811471,11419337386788614382557800826628288273633227730,231610242057292270052319224587554730851325252251323582137318869170033366316025,1043089252608904383339433937858999085605405147165460515791867410441427707276220741931287426047]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 938716397519764227508085886369412044834909365722821474655344563823412319966446429489043277562493437038907056031160131750406951361362433703026810101832662864642492256080902855007853341258617340659364745249166116769922026204688531931544669593308659268999687467868697742884325584427763217413220141343417486946867539843355584537307610530696322159874124180283418611770245697341303619907462283117486720015171710757879542036710756037734372257171242093677348920023708439263903406666288470669481444691608367247858608588346003055726145002957134774065495494353210551251748966156898010605611870543143201608436832953922945166435026420572656171949261617606859192112221255660603086862774611637508983280727249884534448870545320960131111521188776432027698292839145926235655686417543320770152952472223735851595873863624693295904575174884168343001024726690416276266431157208304402984751403697101253139266020645015188945521998140409904522797466911410736434591694474326328404507393802351489532312443237923042899880073172154418755953579407455963124848921450705851310553625640963416622453506469596410185287426930317533495877763389536131204509993447778340750277526131734998217603627261802871896209718492530947794764070976774284750767461488704071563178209314419990259333622706136490318734408269858582951269692738167662633495230912381993715763803979884076589088944138159468660847389222643748410662384877568447598765266169669654949161393351114434482081634645598256008365645932240795783181904243511251480494061511611976116538489259484596030136678769692699202921398375848338906300682409823717740801405282869917311585509305516677696567312970059961880290168470649670655610381069831725064060495330153367726041085138200700676541280168270190951954217524693331411506024871112195295763648618236229861709389891783843938030590102084160892893698775651915025163891407944966289645246518797848561185137958737121833990962185733340415018867843759006797550756078408685894341530138463799536949470981712498129724511087707211702520853637545984459805472260322459077281006080328614370095528750008641820926882693099394505807087041734538372426566049020197286717406386412601021006626901786663109757041979968822895441278742229468539731585720897836393257476624027145710447369351311472281337061971703975342030998820877575014878459535486384251146798789349223493227047171851149063439555086889497981849180000953991531136858305245613526443065935298475550003403158519611399774090658919271842498946820559502865683756819777705365161000015092102675851358637649886338145812408660028874626192301125990643290728141660872434667501875714410752863365153508926755238014905679681950916412835239325343465917313352227099837578847958487930684110451356259149334353009862940524903921243718508743111507847263346640906577089463819623093465163985395820463364509747831662749287771169253781761347855785900487322129447468400787634755990839428028071527674063928779039116294528979699669187356332815105737823997159853258024209349764157629710744840154556360957112917240357910236199232913860964097827182322555915471431773595371856103663735725632495410607188220624)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419370059213156305119233439642479901579916348,309522645611285702908032061,307094757736148505894794302,9456463395362357816086209930516233741516321876,3451261551041785926405275209193240304090989131012851800922640173937779,51428123573013469903306856170837326730139101258523217927844982,93547479525074178318211762835482325764171317884029,309519988901836724865348735,754362849689964227118297815938267477721834624435827848,605616385507079265645241596007574638450954889426512021301208757393,307089591692840209402737810,170160981350517068493349113437782455449,1897354726405519115114060411838746555513290338674438591924810424260297114539439263,1393966071032216726942024587917503342818469,2535602256193627789048201131175,1393954107006510833628989382530218830804137,309522645611314286989128874,2525669720921750189604904678571,286550102550648480237827246,766338759883103640441398003347456776463002433199256758,35420342837857370813624,1267801731894731082500184093885,6277865080990942601899831003681479873019727902396743038151,126291426936989628764777006968146015432,15542774155660136766125266749941777669146632813991923775955833668534138320613133202663,3451291170123817708114033998638526336400078820258433205360180448900521,93546676360643053594585320201895933586046113789356,3451189147636060260145177683892736211412897938743111678071558208665075,1350391974319635105628897405015224504071668,93547479459729328909194365719059390130109411997183]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1078767667092913985750892697437221231439316836264574205455366187608115156917755409108355555017707846260141671310760517668728606873321916186689175792536240247259883683998474980925591886425021471456682935352452516655352755275291444418641538595829449242223171154368547857863183762273686784364130100024196449599387472630295137771024930692635947539321863333726456326577477903288678454855804402428301434208337973190066633251362149488913119243526932433719386398680909541823623089785791491013083722448668336613960674056711966252340394458100478029884109411145919106819918870187319338056853580918453381326340484954282870312403431911859911425273070495453068431498784598647432873716364712541830129185852226343202137209955888319380981514402149144250954319487473582783886353773787476630741390698221326823697144688443833614270111584577582225295249925055108102396141082347969966540970209496138782606617907563048093452998287846234749290516313453423452300972095103255792483542840376834269816471103114920860294921254916352463710680859519112105629836745094898331274202146559816240282796066475594765811074993611300036904374079001614341698045594553486351178252552360159288439887093907855771848078317100637847923692701433400355001671131958188855436994630320112609599539789833351212570307829178599158702112325086136820564418475840374917723961025630109608068232298294960867901645980976975800272701485647250863856488374011339094060862386178665001697092045794959319891403429951250588015984753685120406600377316089638557595613927368046967933053224691870237656266972914918815573052261299457703098448027076817556298420963923287487966049015546124991881440514228936851868074122433391479173131528620291318860794608426093733486876645582206913263203110665346635215978262935284371821071578807889342669400196819381325031873632161443000390510545384512951216283890401566721334996885102475390433981066771527327431914130926728130947401759039763147857130722091315353862475289600113539061422238679753987714480130221424941774520553822690973408464664162555503873891183152394446212490710877864927982319657782463793430990487136326621451641039987592379725090403502302892933711673114321571357358811968841261210224606926701017261404089153275991758931097764213790534034076873373530779859136788080971515827070854118613937289606596824308509178208618479291042069575785956565488159574640650913446043517622035083036442747317775358381268983568835522444062040556482738883322380394842337676842452428102572446705412403514282394956791497626283035342302639007676856008969077439095450080302551590084273906263430072806444331297450300816735391381675587073631785363911828240151261380499269895905184209608333005873051257431456570619328475123023960654902655370748746257853462087018948321468254064991726740317158883263707874540810820247916537024563050225836384935600283146367077191933518208181561733701950885518586458016515220889930617745493309729978532029604909964361590094331467503775676124126546285732574312103461105424475320304746455153791724532407461)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11419370053895919545953729114984617148480730701,11419370057884171708218363695307977984432649907,286548627387671304760997556,3451281297096473780877781068823430992297048923843239403881000357246861,1897368297116772446839296840561324581876254101867552491841354781817472118311270294,1241498958448943219023882228526509393754027,3451189146832542180199442718156152639250568603170448635996152827656110,15543241089975188847963541323348705901239096003965073571697313061669110522750490818553,4697656368543111521769597189586575949104612299169647069702422756410416175275894458532168439040012951600674815]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11784325875196042096384839491748605524794008547345488106502966263926032641123319312008992620658854459016425408835631831305883891232488722212667947738222425644571078863627407634723056468528336750415353735008665085845362208730575479963379046233596873999393672821431206877943785854376298503001255328736688598609073177622251429168565220835920621033259623810087448593993411773607034045803237412634710125301037635080255214516690668792376333015786103126556073318380169557374930188071397190161063026003507642881059675132518356595036691857430585851314204483147865664265877263437008740504678432612087034651382282385142840702608914386863962960831831272950497974868393507444972785934893475068168979528264039058217023701962570190985541593105309331288732666043844463044567977147068773996479250112664606982681726121109840479699973278883047878365150242354765281909362472579692286123063915208534266502240923516997582297766067544712916529571269572623422952073878228645223176306919908552308171473587689104186649845107543790227186446909865682327816402401805563754899314473660270898612899419648453787509147830110972723546762961336599107280901401985907637101141126130008512826865726060761851463124852328184994496159842549882744606852468880343191334076516270778624411910845170927218970509816112271689777304077335718994777340490937816816858802803580820913217944942273094706652678254250958821482630753970396955998753253489178808550263838324677813228473262766757053752677472677896098476786328356977306118335752886592886314966773120707685850629299297261231502660843812223052264151876877279202230013924478673880850755779718240946361661558302687139792952565933584664401575408931140947531633185327776938763819511660490397798861894242760816830292857847583681876559925435289111630543629786254003416504526319814547609904509489866317605406922335031718310048305674943487527901353658552127072340030621058508347444057230978072156432463318840520267428104620982544309934965381990984294169188077205429164121601226762873032905792382755003152955975866719726495485427642715423723570798524443748695294810842502560857850714734905837107234915103732308869899946248606832343510491325379771704936641213416840362313690183141976704198568040491864764637331391243485014357966597889307764118033629241599738082728939783808305590238969130205652166761459634459295211703833937209202195781396331330131990195865137439094235301780782756129188243461594506142376474478278600512038040691869391185644201827531822878451985641552920472443554800720614368436515340804165037517703437364084137606561247193412164852571944466012914358411701353727388925439101910039406601628004643265663831822368622891047666806167088148106533234540398154197229097048012739241193450302679716304153985853522556321866330801323757599058729479510948041423175263376094384880362171614018389945259412620256969781989511834340836612711922628)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28640030157253531367405363609253959,309522350427358332196894793,170161630585714125146778825438753405002,64474454409112587928980013229250328653,766340952447857189172863325615924846292198767743187037,90623271601752383248664196927726445226034264848485,307104349052096777432053902,11419370059876877748280844202767950205628954800,1393966070463982457587508165980841678977206,80427868191265308566957683848541911254,11419364617353660640084122691716182597678381459,51426725787409278410690605265972640787615904315130898813991325,20771534832029732438045746676873630,2159197151871067814095174744481,304684285605361614123317666,24339961226686310358480019850049957,1393962083591539070153092104366002280315304,164843744432811805989087662086575929771,147561671156641343425593460808686713262,1897365583349448366805261315897939935737955264178267117873806285962205237546498479,290175256371651340632734129,307098446130153936842045874,37488107697127641102771,85080734054267234994841383487504136633,81756933848534357692519516704634190269,2535609513438434789498658208190,2386991415660262021921964734911,2416730996874286876269943765440,309522350535486475164629442,309522350157131355680291267,212794558696989131641502148,170154327907980468698403505511684651461,204721233600895253465997573148742957510,28041933645486076705224,11240795292971032081820314341536820741876398538,1897368297447395749500889597040813264453660389671968205933978330514531198172051915,304674986644565524322433484,309522645340992756230633934,1897368297448137151325848078649806123760254742887005740288972696536740123814836687,308310177638429583765125585,275662537428899936018872786,309522645377118313494067668,37783526007417282214358,2535573241531181121590555883991,766340952135516064034700756840531289987047354179238366,766328892249117702255048035318863878920910320372005346,169495393806867154705285850161490999786,231612340996996550850020939910242273372809377814383245613742451309738686593517,1393966071032097899203296883364016596695537,1393966068922608424328943027568385516616179,25680299837355900778996,11419370058548542426069019274334881182622923254,3179141251653378721865571809783,290167876593017192112175608,93547479192922694097918085328174245053199984343548,51428270755450060776442941312696918257331099486150023102315007]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 375607566247666490480034694912257298473315572151650606362862677465857520464390830307761026917765347676284637059537693998739968233750180635184148996800866968066816638491634589475076736795632420628033512731395998519565608460156498032782581280226658463350843842436461663454492894787889823205718066502705215524786556374965475938419869708493520138956889821782121396642251192651161453814672971804349094243592299969797836335545778612294701619077870608611098201970645894365204645151264054829412100529544305619642787421491351974977713494005025265736619230338527149753439170285521736786295283861405260285583211454874585294596039819320058011721596923917551628369447161363243346204091841974770481416570359964323793749776132687432027838781253463728835072077367012099773818027353605756078529344696383290145125159303076438949956710215502210514661737081783549783029204631991978976511072837519201498204733630306389315652968492478361648269850071901597146317309958129289308823995790361030501455237198727748456887143008042789288878663500142433037130645206050828774698939244576685843414903774118198594603978286661663148552369812930220209835309102346948325949681080426329819224067072709150368584683375119431591247109987613498506456907900824259929937942691409564293487991005428792831334084556760517490518149352555218559325895632680046713686360434778950933207445128191258252966261597693816552797603764926949055954639975708562652698245917866783813628206146929448473045783001261996347479068329266142290494390716775278249223350414801651950010749635972420195423606051739770520275012079282443398107073594210240695495853885222327535615200346469809421536907185531674327409138140108902068447143937382069464694665448434609949439940499589557485157133911037823662522080699933741057879806335026715613575436280523240508116449493109609001700735396353859828343735887628681286593367489716157980125390752196642207943108712160209480990237856659409461328010908565823490368823261721193773266435828962322633431332022783233193572090600866102538153764653768524321746988923044945868942535426360468661688853873043050563668942291292268907867868252375913310366941224742547916591971824146395605351238670379180698902523041258785675004033228318193475202197936497995796142539074505620105104230632813084207183481118088016524058031447666982207886772325459027175804603170312249298084455308831834424319030313382585785398220250732752339619190751448533370479268620421909498117074612913426221540963595741069249302953121316840321476938755639715019635458188928102911269817902703939659457887817135612711598721419622024913159034623159055597698405322861928012879728081822165083730981728672387054557138887648460578687245590822301950813130947908417007742074093523478148311888003982096925674497383131795705227292965132264482307161804476957380011344724418710913263623653342144205052994818889897793710805370360127895898454254388514717295896000570311739515631716046830433526172439203021514491031615908477958726594930523214931754399515825000999510391532503588552455339419601355501709052698138364972503600)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93547479546841612001298407473838810142442692262406,1393964741723061653503975837067089735825928,309522350535479910310230537,3451292827882724313537907251866285533316223419973043659720174850718244,38483182632071118971909583063071214303666900744860683170686290386082225423553376608218169543624882398289665079860,11419364617354309746535426624300214626335570486,4558181610442865208,93547479546841611920168769059675192577994396514889,20528185553839712477913340313483850,37192959791947214535471,28272950384693874987264395006296040681729876225840482682957829639980891003,421300394028676832722888439229133956404860023087279643186324814727,1043089252669612775364764655257868346222917768112294032642232163855684657557552951694470331284,93547479514177165423756448525131029382262547004315,15543241081833557573464746332236501273519552851134557436718201194699073780013425671165,224885881487146086538099710,299841054181480489702636543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 182496217487030369987163378785918798005314055363200731792137693378064230779919409214435885085282796283912264295993910153622474937867322805520362004047234672888166945045807270338144883848391455705680776881138440729755222336881690676550320785814514090190891610869893498258737963143459322775893517233942138141023565539353118864137372463513023320161266324812568444026909155564290949837602282380229517151468296621639838973106700580327332386601522653557610755157423890727538631638745806186405670260575784899405724850260655333261781132451486607852455649990946251109607762255688605462552259422636874851661796590359192022309347076080927122606227499809159901701387755663720376776273234580745713320217143771668518675255677171756872086280356823236958249677958443896183928287365839968519772129555154195250797333921945326534431382383491278706824776787856735271458998328655363587064491576003817666135493972620977982966701869748447958406288118664909101309750893379313556617620385509872722728171841284444171018732643570025653567507247043514113261651288972262372450951673704015949846901469679417739578215289658014601705222869652286267428622711414890235096526073262900392160626198875535543984710415099456978343450115845281027442309896005040089551037540169847627269020221541035774107896372566621018981084049879417042098665902374402458972108995171662955590382166817884991393278399801235563829764856905546033966080255116494482872890646580968420092101140774871221720989958099446205328105158141624315411162021952568554307991662023608837331798939967353557808238299173871171079399446507939252750388923884061083963781705537524867946667072059819907673568434508678506388638131501282052822941308648524702164838478877331566852743515476134572609807014815032533247638545243481279206141734082850662346930177112646242118365285036439220406214533903665233366557003378528249491647526306936483401915824259008978691003438680377390401664354050700179856880952497943437829088250884975075099263745419042417096170593818705464293397521141953701487004074860153739653981054599105811680213757024778584680297087975105126730666884738131317191113517578441454246247224682268395168726488941697080057256967354898917101801789747713861403647866752411510342466721311268183777216147721857300225755521719138155694438578673255885387384122756781955272339726469319906844507589539090239292486644375325978274995118659448413674733049102456998632295544517735806739042890732298151470048584954766395321944167744600936816423468013430395329237001690797654471589091532335887793820347513409209819518528010968169404043993761905315647224707802997549883265023339000941509901326688927786718722607309781232834663290271507798310566951409375620417513233008393158081233896385473508873257470819699402120925346574520907470602851495622395465543288362929737854495525981154691057376640192523049718555557261848956915552615092388054546862491626414709526947805291489)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766340587072420629869690434390479523992335470537981135,766338759793878872935079886671093968979403028117044442,3451268133060015211224328439518467751481150119424434157092626519473445,1897368297558592133455306760863974950657215194800388959679983692387645194387766573,2535609513290716609567498681700,60267435321936355211032762917984453373251103277899222407593362,231612008904357048436231918212105444916209875844609793101393415583099048082887,231612008904365276361267962789358028330347223446797313916261945722034482757119]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1695734897764887080552375232515434223903032636373840487034669660342126418657543218017969455611928670710883405641921391061863248714063325779985354855514684834338874161447596594503105432190564170656224509612429204067101613056967131830967053040796525810141167597179988936433434439674716784485381335371656106475697062627380704310315375129454229764503287313304458452375253370628879686754805681162628116568998329477656693480969020406385260791335917568830672224173549905141097399290454817910949559152609546906835762838573698718124808247472632647912806170487768353441654706216595967530572432240440835684564588599586815424154334677027984848034732415059279993541078771339318780160928067886547914202950197549042526136060215469969304061393418467902414724070979629467925010372933873318121751134278848931706958642517227436932181157486218769489974353348051852487847025068476100045312103146448122341385019354014759023878589423540991123896915039499643116086766610295698244144546929245315373220795926103150488961610816188758287229264556674136141802936391755557569093104384933298412681248496097362607010446366414560716561838927943158268185980101910497562105577594513998938752193633140185410698705916213510980487559387608926003350925232239689284778101545519893099366688977000193697830623273570310766104718490089798838486002528870058402497999196666858281971276562054123417571222328671848787885419114846948116717938313575098323566952160312439310795350678954749894352068701474810461374183345166791134009327941303456180489351973872743130490554636095988723194582826763720350846472725195609606631759584829615163732624775533635421080879915337430255681378339919848767069412902011247352149327953048186590015589450983223518168537027231141216283639035394007129567623795486441102299472315066238001364754481306419878303289764664920533252605050420600209823031435703798721889730376708707700047594686882785369787948682293216120956395744546877061592501932457112896807373173975019756636235680461533842299723186541601126649522796537076126034645086359877900031814111553970959722030686682808965088054488619902735015854810952011677788111064162201754125953384045441783355881287998971173936058660000770003795869130343636817677862174769277340521197966718371955843953899658829882429213165103984629497763881340021579897141634289631165645262669435958391550193632221899851011031921590625109496996555488726343700057427328632855480777605084137918369579651282297608684679283349856787739934767276094387248376422722172758647824532739785679851961470993582378733696326895367826171024471535658210507859776651131468399065115214460101805239594763883952935789874599445125591430419803301305965188703963502718970661514794287656148035288488384309836477715137858778469403847716386936721468714278438377531503175143830809838262325038055389492129080826439988987911192867127680874271424720861530305140191279093090700767794308517958281075930959742)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421287737650456803624987886875942863675357113091016789177985318676,10385831787681637027841510403784469,11419370053892917779057454653960678884759027481,3723878398533872699523302997786,2476171464524974373866021666587,1897365582687419980628820789220570544505965156980259462007721239536637617196744489,3451286233610268350128045139212373374371826408870895200844306594053936,148887491024146616430709257248028147509,170160981320802880477821166983538065235,425574947808184233476800341,127328348626168814799688745845905075620395719844547235022074730294779284311121386665688936,8631865044590599860111704033701527007841442046348542918507,197400175179536548943342957997673561964,3179097727815043363390638800749,287133694214766172141049007438925545328,25385314061759374737265,299844891680778949317246834,696978713942564241822819398456502809280371,696962762638974773158428107024908833275764,2060145022143431263619228385141,28272896464806968683367122155634176056333076897573355105909606830935293831,20771534851374611046784113657495432,309522645665370679878860681,308303831273901293109591947,1393964742534486741096856057705977070993319,309518217960358054099697577,210378476503865357088735146,1393962083753798385676933706533684142391211,3451243450491655393138446129122859570503681249553329172241053471653812,309522350283232149005582261,309522645737428285191503816,153191099588369945920623857695368060658351200605006719482482238615822449036428205034258386,20284727257128865654763462301925335,11419370061872342770534600990297404493646249945,51428123608936085182327533605727695137681926035430233125306364,231612119615394493542542266000951581660758302160992061412454550561474023964670,433464759967839014831946307659803781535293718460712746789084619725525404038188946874111152408862473329373095461175295]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6770767496130605758446701512364759555492981630682209459290797076736131925021109800082071598186674509337112955454923174451158809796105264243565588771245768616959824418864703176099867382571418290775649011137072231214020184431624162083601973247969271895136134596247626469367743347049912708997767802230194469507629002962779635263292694219953155434239990428783756619645827107883088452933785405152537189722629297096738636541658926254279659040302780751547157606236800653363267838767286649920173644066831270492157969751522363594103188125612264579586581444931012824904166991752462352524732908640339713197383393266351850358410728469127353397576090870681375260848891204272080534003915951580849577997012983163881900561128565328331912669562362999155100758670338616492854377976207268366254653281589298609790272254060400937069531430535024224350951537981136156536508639164506360762699159936658967544525405603200371456043423258915646743627905956624665133308625453917486925833293447119097886089697854995333454463130705662273900348754248492921003080819402819776441382208605696858389991572904791125774845752450109386307705724499842947714300217474423646608196670858337945198084563980206376402608562327858775436826275889804629839239723597049383797666551637911876765675651006692144379243040766789663681560752253720945356875524231000264471304624328676479378149786203629155960937265186130195301333580996734821340936243885854807502639503388689128133493497696838027179695408196937586944184785487200701232754004701639767689996552195015698713895543514709578225220389455632901926424779550600263224019658156382153264878292682187462643288178249271725779095152265951939641655327890336195151521930609171783244530367601287005414278559829989716528852474601731783562885422401261388410641408997791679281943462567198883700885751644377223278429577265940480028223522149970497151358489333531269766202408647294664087044555892188524548293985870086237099453031755521242022750211848511289722697844342404985632274043035654398187162208572915963311593920264762372312238034867493728304572911587761453206824318372438120762251113231893817850196469823672049729018165129014816482003769595150765951503785084883929703147549710050159878750929194749846218414560957061294038872429011483219298532770668761919963868719770229762381703079495684177454190182060855991112419241264527907585952411650351288944221912863466052790027688749367643188577437628448028491117800816056570991072704768240018580746876638391701100989555637352925127955302296672392317902117432179565351857214331439845057728292915894955255330568521099054729782689690668498873409255734453496511778510094229636178088462966656478918931606852925885118688663541576606845599487776194392485129826434136398303802927345494011938845815403002732381885821161508451874417782534301955255289649656669512550893524972398601018050927811167454852939390610815360544235119693241742615077750120084986258663375045930147519208770096616032472824980666211980766449639295483302167138345304666291885257708605002769415057760576803559381712092341505169206477817503135374420404186)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [231610683769058464648303498792041509750810485903924175751503669987872700842176,127326405883167840388098160528133157597942189704025572639560145970918115480544010593059042,11419370059213156305153084248035405056530170086,295012731564574960190144744,33832327020622881016240913838129385,421287737650456808375002029006122143781228279970535635555166634221,167496845531464923659372865365417574638,24988928965839043920723135146279152,167497819087125898939589250229447082226,24989166711981803550128397188645107,3451289532051594046881228744640923347718742296763462571532205033439483,51426725787409277786253345673466850962016699102262441542598931,459410260233473144847778087,28042438110221284786472,51426725787409277786253345673466850962016699048195056489185590,3451189146832542135295899520750896456829002664553780961519608341119304,3451189146832542135295900769592627574543898590554004229827852676022671,3050406367900273920504092869009,1897341155253214563862958616321973424199423946568301236064974719851998152976417189,3451189146832542135295899342230599993298582208544340912235642174226916,28272572866454307405231341239299859306796976897212910771383411340294930922,2786652444434126871781154452361246681145981089024352446948281145063219592046756345,1499385808691707334232557616236543527530043189252956268833122902053511584325606189796957274623]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 55288984224057695681167452557633117466052822848854149455702471781274479254780838840518967129509909685407995099914074960492955675890835836427551182998357823141830881666656429829722909836656540469940383041746322407863445252955003341600379047787783699086618592550560304589985521837193216512501321504203304671680544969952986928097652854250063291566708323050931461851663409964232520312163517456537463308836681279260757359630098560494727745091677318883962875795825815594088963063496823324538426452887089977182508324097885680939632608969045656644414416732312997292426932196878048833921453263490417363246257381688273946424038392640431826882507719915749935003452217897100228545218603679686586286577953363335754271203992679527758725183405595384875773434905678393410410360149829397650042417245033268642215574614017368796099685678207674829266017855640301968274856737318715065108701853480855476183971308319538453863629822458101773770762436375579251931959470157163982185072909239980308923515072453193673102873871001716638430954680504511332310339886543251371756140556742086643000832273158903451216927428727758845632570857862925112733221510718714050037268238894808013495483533865861381530171622570416336744456025081471843622864107008620478414943553085963440382505869929383049706048425825728937840802738206110844843532450925746478742387487509961351033620299499004807043886512356157172613229547144380938187088491081383514762669262968729867141715614090353308873956079686614087066622218898832363390348656114766220872807363263379953625867162271442528718959443836964278757942066010448489973287954069764771396501773675929625096028559713518330473924706807498518297637304136888394371054185426064478219616142586541591763575613917542229115737277190666289491614511863264554706829581754612855890657719316659959542703003601353658719359435588093029011835571778412890592582011359668774437897430416822776149686663397730099396536896693146699180876311027348542140948644645739908500060110518813305817640722690978555242414888661888924965245313325189670461140996405350159568047090184533700995779572560587162462510031172167720053472964355511474464049793258459987318908633226737381694967052148000941212461858393367482904189135653070791387351690749149852178635953853204334578433010131830939282872556454612644668115223680358346836618956744999215522309132518233430142382169923019215943523169399142704339979450043440274364420886129501014910413978206716319072148900188027377092950075552128261634074180778858258409715514992199512000578829224981764357677871381059680669605605001449319604739754864382324983228598457846888801858851923395332475443080374836312956430166528437331096727436004177740743706654072779320097049774179602887004517440234259191035571644678454740675140849491730868904684079551266014321175905987066244374733557612249354778250372805871867828179409967050810556140038321883932700230775543812736286324689398130950277952136859013)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3050406367162404157555710804527,3050430545531222493149334389300,309522350517454505678586421,304677644146900954252755510,34535439787401395225143,232141652194122239212700216,3451289534462001113269714157953866486230486200546767062206394286391865,45168479282544281967108338259585200236149775361705164458788835614016029242,43843343983960493719920865134028011349279162439048450240197630963046564411,3031252380862857514354817243614097414360356251475033512701982752567208705612628540,33647816052534278275646,92085665628290554512216082507882796088640733626943,35422018535405177455169,92085665628206141476116065387122437783080829502018,28272141490852185172344009969047168670098132980086976180982213348814668355,5351970701167052456045027482181153729160054008672906523461624873534020,34977837320018503057989,35418919665189675909702,21251820216580740268615,231610683769058464647984730724363488816703354037100521313451913256068505846346,36602159508052907967165,23071475820448961787073900506627907949083637296326876781445777311734859721526117057224,305893801918962566251758282,1393965405850192578954560033538438130811596,45058051340995632946509382167617575950465669914459228275540843256622269133,43732916042411844699321909042060387063595056991802514056949638605652804302,1897311298298356538833650186768044891222338511909484051730784349486863790934999759,1897311298298356538833650186803967871653815527892712611938247956977491518182834896,3451189146832542135295899342214257134928078065206354202150721901478610,15542774155660136766125263736344379589592552383324622044634196722777096457509644419796,1393964741723091368900179242794434984395478,307102577948492919201317591,15543226267688441382926424075025000680932647415066999615236420903749579163373730185972,20771683422316460042462569393341174,19269194240849080712955237728371405911904666361,30830530399284500837718460707816186,289508496070556142873592290782965366271648068552352209168632434633790047830785,1393964742534506603748662604112190328193893,6277859092852645712595539392520837855965641115730875695979,3451222058932410217455148100223477755243983715154617641497153936212885,51426725787409277786253404159660994100995741344109461351875478,4314012754481752823950347401673925171687504240668833688027981790757784,1897311298298356538833649843483060714935410858476890776307390059186021935622964124,37783526058001260561310,70000367845858703310973129681140929084391242727434589432618650750931874523971923585358214645840528294,20771643699415497319140259325002664,24340129586531653062113214096360361,3050356800613450082207563695019,1383048447557819633495620414372115571852204,1897367392932894965280440200238498882463492578015561113588750389492779767869391795,28272963879486593226468807861694714239079486007653968357938320744135967669,11419364617353336072003188925779986781944136641,766340587072377070402924368344947349339833967356658626,11419364617353985109118968259970855498208232412,15543233682906275407282849909886767485032344741812591273247309206880836318771639403519]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2905362173423414819833986520066201240052525157139618847920339208313504333369191158249100120627138965862191837143866650170136395074145340313237179530875020494296856079047891673492395799334183210146815702888168352541361185390997548709348167269486059326629540642213508128299446360243411108760524009939544565226473944382487060062674191943596714954082652173889010776541554940206399782526248633861612196764713551453475708205833277936228649015013187510540820090708434899923454600795522431793673954024808829672337194067691216564632258806584285807788278539718587042556527932687923496819917091742719842390611219904658729107494314144606933225138952829834249465342460753177425885700406222577265889202002905040072803749451460592632832373436177564548964260709283279524168559878766627806118724323816134989269437230620713983159841403419073736487988168491716177926422115181554440537205111856609038241533039644506498521027882382278596273714218169420155808764830020985513556984756562884300165991928247966197880666633474973462088569117800195877796871453468047603783409318880090151704882361279541167591972989394926806690803419800857307770568796312814822175225421271899427031603586462558707748208217403051316553215349411186240448373573375277244738516192821422795020844685124677995364830974463417211857981083046565169449510287029931191709205276547276598296840371540372570987099625426064111404276261666599281896091780000301348052786610946151258236603797780394684200462668024316582697818881097216636487193634763694344890596381628662329047223080777517215497516452747196353729021060734872188062580254023704473481963421235008664747128378618431851409192359131169729479828327266721868075719560225743732031587883536136427402407578941905159756352054184357656353014646827519139553393299333624549203301356785726259398385127925732405328868098131325186823804903973238547258850958670742456585327351809269116375446348272034583671620850565409304395959651004166624154687384984307753018678644309295180351712721020449939063966774233555606891627590861288734199044170635213968649374249933323553684830768829753788736367687416304628071757055175600558131413003027565005999769437867690294642387309018781581192644494979609457483002734366774575144472435852798926814602802737032977114247073875492450938261774646422742345363765183352063683703139461172841478769771730945883790958849784884278750227406519053774078552329576318072000135736810717880203560937351877179005395816782276109986254746767519486233260439855856285177615969522581502112657866706499341596178267784219748872660246935172380421635516069253946093566386999856475218285710073043063551148148922267163837897200537127639198481673173171452916614631726632317833622188395682891210008955100737708281282955792682387186000652856873497731542936739039705351677887117509348317966665387713739558646026858589214302715776642457905998167076962146896509032270200211538158472267180641270232380898672337468952817577261773880677940951950695769375387641912753276522552843901479209876874670698809894602414722876235578341453178328198531530841643406558488387388108677460379230406962404457466316909234596825280772920765696889446)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [159158978884814631765129556182162471444899759516183772688447373340131126826388914866930692,231612119925494764887731785920300896945832822799828441502811625252446482121961,212686865038518680231668419382079178033,231612230582595860207532823133256708041750546042733086550360741520431373010243,9991561500733936640761636538510826897536599386,37340443892466804999543,231612230582595865832061183318052552303324443666703137776031527854165115979189,127330170330368208909578059847464933300589098148722204236301465182815251823006400197346764,1897367392932894947176676193601747929754012882530647768605657777741630218961864157,231612230582595860207532823131064321628836500101108278455384856971346279581177,1897367392932625339478263443026310677088710609965580335172518814550641523727189499,127330170241425409591114949410248855719512492171516372490579543299187246257527512326522367]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 13930164035097189905351727551135430318697637450923244403024844196843262589055406559828397340432620505663285965022173483855472757083822884748849131482976771064724431523624349694118335908519575092121056156991912766471965643912073137819349831374852225984302619938634771659401936139234250705783035097806424987277116124993627941785566837101213833619343596622427266920208376417463042793392224742634096609442924010203400037349260425774807020036463407828972128765445238488977216021604345900612481743257726409868227544679894954758093516839504549191297287580541166588237859636930490853570858193908553424036042496163062852262714997099351907603574933985275908527947261098587162862088851479494568639187049350390275257236418511636207631590043587094494124563240620664442899309731038907561714656991277824935842215263524334646157296530147631832907316077952983334195738428102797851261350327441675514073127769390217987895170902620001460143159121880456625509650950716865147092873551225488599245909631716410012186572468938214399000744897443506918006394179657278943567484045302535136599058893825447628741109866774350136561634662479864756162228123947050395533974237642793406613354441905024644276928225420835480200448119215005358802083460203639040920467623318014666303630670413287516248276111533067357868276082160273499026406688674910418244602121032370655725721227285806947542810477513549456152519386099415509603464228618627156121984155003897506579869590620205004417096689787542084447344289992292967750128699639481718623697186019925514887169964300843411644475556278009415085340460753628026618076566336559287241489531931779231289293313209743713999705830139128256978745421766466827099978675513581016136839257880882436309685842585187150835289498515030863453947833366270356243028701079592225506481498282694275635406057844275579405059006272120376895952332007549848794019206745727062492255364593700660031454430678731421248425958587090591110329218991057556402894307988050213947723519605384830196069160420517351624933294012981533503648574814773992219599789868670276821395353899075377712512632765074408310459693705518927909427226548712434789455361199691638605052168846682008780562053624884017327622652798871963302855037288747654164652391488425344128428829353601694350237599331567102271471983534947705350149305215081590560739367779825559971977889986600712338700815606787605893739886625639071377480929725638836132703620638282900830135349529437514571642949809862210601429909560945727311858680074486004564378238243777356486947402022974426107673158524382861006502501490832534601873800566130848255133804944184053543347256437316638100564083253450491266603917724166247072691415887208165897046109902191184662762067565080093368242894662535071861531941980709325113701673446200271680565915860103227573403765217159078091080235526175556112810347281078564972123803715413353775963632323371556006877467646)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28272977366039533716739846573616250197498403655204859009985202028129732156,25962752021863400093065534578935357,309522350427393520863954494,127330170330316639281070108066796594884781801556805731258872353678049118891439844353689155,127330170330360967044537678162213578406596039763414079621852524062013935742096433530848839,28272977265654314664828261244436977967973465122600968914351165306242516553,2535592586705766480248910169674,51426725787409277786253404159660994100995741344109461351876171,28272963879486593398108308438674266375214353048488596923237102428699412044,24339891873029890508270741239023182,309520579431856258723268176,1897311298298356538833650652742479421346153959046714550492401882037845168835151444,20771465502551238450135912693876309,20771465502551238197934333561128534,20771465502551238738366288845588055,170161305888864466116197484556780815963,21251820181392072689249,37189807122656219547234,309522645737445873887757923,51426725787409277786253404159660994100995741344109461351876196,51426725787409277786253404159660994100995741344109461351876197,1393965407391883509142866533369221373216358,51426725787409277786253404159660994100995741344109461351876199,2971207224918288568648252933737,93547479546857567037554452392030776359705116395114,1715311618479520452478419367806162464726354056373694821958945770234401290767262964515269822066,93547211562161028175344414271512174780365220529787,80426163963710155550623246373941462663,3451189146832542144276463089522312643669993501257675744608617919072243,1393966072005891303908355553006617623971828,1238076662218841188254977279990,162183666115914677894766642090092578807,114023127707281764789457496011637037630106880271168749948090141582285948745813404556155344708524886015]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1992850539881533545384375644110190196614510887859915840141132544373136906447981471430749382431931611824589417703557074166258653904468210606838555263490872150256368921946202519064042807842881591799331923480579094116627355615528322479931788080254171424061763130577582188134091226020230011246183747395491906059440381150219979377594994347253929383186063260372576925175879733066119428893461066651523163827240581194044523504850592328942022017226328972672863064271686593197664200600643672912063139280943166030793058888708067152494350326483947502703152672556307470313586392266920476121816706912257931200639459398166204023971489176757960236925595429003193673763384960794253420647025738072806205959735703497435931850060853290362475012897720838495031100840912681853236912935765906005021377605300787545830067478080104081190431001071604782986934346500174524696708148991839280741432772139822383612427417924696970111069834511302247760044383740785730642436321473035204333040563288169871239042146892054107802747224437591174535059212598933855889944710548635265983582446769681042714943800299192484834200660160361012150018872326792675047626387950394107140244247489176870415080513449655226331926818449974761118947610200479811624212960252961677733478345063485393628074869643392264212445471744679604483384042286677595213054240069383964507566362866841724497962320162694723751357739444292854606615221502547201341687899046747393449126371792960796972736771108540212012498322261251425821582234443265465844947104692982301074451644854124461606299108342270547713869756995833133882047058198946876673228712149552649174558955047436776506589745352577023965809820892455640766172880067997506561064209840211580220938433465038951570946745982144851197393557569675957936354671888477484386078824441643512085852381581979270571623412955022334237095071482721546974635161426938332438245054446046752247575899765456966178195558930605834680593698010733426757445474553137323041643396537755555591011018334141096787998754121814814837101338499776197444140961371727125170922052788848341227505806324744664307469008047046016174492700056227217750910200354472805490682084198758400307565083265474249582205305525068879307989741214168070475495558555725446887456110704589615282606414144617256765180331593389904152124941459500205213908485266000041942145109129984705181988577923636552300173736869529898851069869294915857844757233006320612470975323083564928691913626030291781697623304723497847949767421253973848557245939137126479375298349602075554494210685662571902831899320985423291430473993494840589155444645472448787361740367258969373307784067845289446735814430277657056456962617684413654853664043054062853935158638140224687725539927970838210109019082427694548463532717788923637575556192583753263868712504426393944457354493454222851821414368667661930717979261876204939978040093372647493954597742544899237905145347253227028754378327732443336533798152722735004635651280353331457388756797593696806571335874790137797232908609977357917)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [25317301313114830311958071623946648389566570726700944724886126218864603971976814184451,19489294636437643099199685903059264855145241454827761694331958130861935822765418137618,14273849069193560466680124964324765845597112342,309522645683327904588482583,157530394208515795597996632554759178265,3451251682433963015518168467485665062142004077230020998469095751862303,35340392484714519133801245914512620780562699834365632631577331735441885224,309520579377813059704211498,2535573241236033231804097742892,3451282953649171551001304298510727282708894484615555385840519821052068,28272977366032101383079868221325580095885248837182963709209383967126374589,421298785594716364705398379404902946546055222407096407631049181376,20771683313496754433417803426384066,20771713024061091267226200766695621,28272707708975181022711379083430389993438113434081155151767595150019053767,28272963866321753029157813009954386745206154114951890277858817876132022474,51426725787409277786253404159660994100995741344109461351876811,766338759660090741279278158596985035487254852591667410,3451291170123817708108918608940021571878374461510375124718405970315476,3451281308144418040433746089764461822666045926626230468674697353414949,231611567839698687454143464698955170035699851115520308411051750402690407909813,3451289535869420528004577851251688250617976773380374586202704388737467,3451281308144418052407099190245539798052035037886500808120917883275722,231612340943167167899573242158106522677194281608672254809886802900049327999473,231611567934060146293728025186331877880229848143310497026191233930440618035700,2582562669392974796326699054517167109562285750231349865486107535336251370663996280044403090921683361143240035125357890047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 26321256272315570584006118864240055284702530946753678675063678929684419726050781463731517988103885691764074431116664704385256337146037998994441254775163646194022343069081036465972162983779288026479202379710585270643399027940159205007571152730693844351871444277682471877747927305119432438269657456820897511912452490395796287315702830459158666704364437917198044181239723415529292851640626196576765500672748857098084377010665510659083933824957226532251017844138682372392057295309932766543765416205983423246550213460166941595382605530006690733880581750954330362094535321563276669259004984641258329697583939618012172265824338245067961507478615268169412956978755727670366764708802532922480543096029135214022723434050382252524190760777844417284276683946192676999577797867566775253322566109997902174542455706629671015893804947342251227324404982088700182909940506382280879512278046393777974194969673170978178586494822214473922978104726608604863794095383233533349677299605117071412564495543440831585894678843015426765514249536819410409607908414240116489098919082387274915204033541064412000316774907754252363224719398513591391632845981501336392633371893951521209866070018203611474540906247180540067253473314661582091166586109094575821360232362842565319163354401224079913088854901785365768392311816445948120801037845083490871504201909605754147014251423747723413937578517136456725189735636843731308623218527515467295984855965096072649907033826292601726377396372022260133192770440996114638443810164112943217161953879800493809255745935212174208350445002980886746106448569350711003552346762505229521399535958272721768344916799447630855084306933299109820602245605793957362626564505682685826843789015442215786878639600225200177811592928411562019853382578740638888395807125592317721033456327885729720024610708223604161474040119026251860524911464503585890350408570904621451272043306771052565222991357503999554339530838794235579946529560542148041142098234404658641596092171456088092040027698233632216051332962753182014397128645357982601214418493639928738768963491912627044461091818832245804395982584479109108348683233769665962674135886988158037479541730282820296640439227373594583105313202004116802944829622731931490144682757463910878376725521776861487900227554073097325077802997778460014372740075481515052656226954377204937033629577587837892560055354123452049119867493666772756659105427017500866830070411601828763755718773646772242663272023210700326411358623995714671506119582965873988951150706510167953712152198120119725192934377284124349022740474616175479612388325114526915294516370635033601933321423971421113552728304923782032215474238475794064918474093689920658316470694625466880154949185840880130812132497428117616250432702316098405263393662369868016403186485433993685039525142190766247444171132342477259864106529409035595131659426892216554078131826177654237412585241832832508900806499715343276243332300692280172013754847329130697758910243417374926878352830151590430524)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [309521760077504773130832443,51428074413417524988451950607055824257643379006698807914056326,3451258265255759402186447642020311271924342929222336628983765314488967,231612120033354304239886855379995776811698203001173683873725419697156379298445,20771693319792145966167121294969486,28272909946427615160776379565369554789964426521741996343617660452743334548,28272963859738127861828729851058968052884410932418424612330715629902285473,309522645683363088961096428,1897362868810449805727206751446356169926566806941520493984596817967355126478719726,309522645683385090199997168,421287737650456803624987881431424992940341697676950988486131600113,231612119898524951019147783042759125831498081679025624751826049329154717829875,28272909928323851129634666467259588123915336207321910477760890415300397824,309522645467177112707255041,28272141490852185172344009970296162847716228486156378159981369423962229507,27451889829973887535877,231612119992888053755836687009680008107615524389747802279812308768148285213448,15543241093599986824632828557318020713777860330774543047163898871951326542276303178514,28272977265655319050208637780950262543871114796432327838641913051718011757,299839283294049413585685358,3451189147836927515672436078653310262046083566847049268694934646344569,231611678281121859160220184795504818859373387420759964381630996336491017194366,3050435380791761079498494495617,28272909928325458165758640072952017020941887107544220432353977027886238594,12683677967268231540817423131023961072923857556433920190538917884774955707228951623454798834649993,127326405883167840388098185215522454079602449939581861794392400294164161520844342561655740,696978713618045688164392671673345446300622,127326405883167840388098185215522748318746296190259000815410124881826085956149755398376424,421297379523927638088907280187407534030885557543024944157178121193,20771574454575241987790491187989482,93547211872565014211286403131983611248047690271728,207408561427552123459071554418714487728916488586384001274939865345349933658269338091572223]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 6060985661968244836337886457731606067341119450410719666619513778255986940778609230606430613232408491885188890215427806369639148636622944865743904370198232837689567633889131872346308375683636399031807094452617342290175415942989127516776399808990694623794998408902847134685985236515684287313580558774638197532027925546886483661513937550183796335689087107862293097736548775791937314433346048712629429941977778821168326625330497204155842786652145836155878204848719338443557747356745317361004453956271304144451714977170332899821908762687449749750298803592527259222027725892936585151105093630560894511118410310124203464850440326528789714577018332342665844580093436899586116554981731566603137062655927751251278556515954101259871384029770072706168495717664947232943400223289655000133757459984835292835657272601925989182188942645387589224755149982864466582584612432880253782776783401732885951827187177643969752348161552878795497586290305217862529812313192325772358003781471257371446528226570800440588749200918268863805107357754980199654962765673398669204167785508530604365689145430509657834308068680786071418595750781932658487819720850527544130779932984611693514327826017475349060746416142239584699611051969746363182448894157030721568609261642865425575810284295189648864854287077669873392712893965334681123299587090456506231016721014528510382780759571590524323011044573189767767256822874108771647713266041230001552077977637680141745060177536798378409214041380142025120311632556775841177687749210989384600018617201938876928653092045084143589679485959105975530305342843333406842728462971778980522143504004431908218570559669740401949115968494037639956265946792839463144594946836080261762707874891908979275291076069293893540482614533968086168813874946859950467017278893222409167811985255549966357388001317735456482682340260627680408692843344533425973449675508376491789596665388421651667787632118155815403179793907351760189274971746729586759369820516624125871526214004798428328953173568297672557981558914987094861395080538082739503558106244319822732100251558018937439753580938772299837262949774631933036580117770667637404930856397878042297681155321867415115568386524852231702095358206816844009453360721218731069170435402187607117105929389598330998285842693627410259083908327989633106344391141541066407895332889532493733935264495991235769429080620856228876061777022028693494191131721193972881448715295672370444524058226251836390122835102107941520647397754162711443253354451060352669475772085363056222442463223099484705464158116932477370800349897054251049292678940315404529516285784130765918610347686755825118523405443973343107228520444827970514415256339094540264863806406305530457638703461049406390124238933138387775259352363192593616343596781054326469009745393034993618565465517193327787572591268168716354361254463420531066091549819425880718084657292493779070929257305171584191215281847841351076894608989457751425867287870602294674541875696161208998653944200873519594279422799588525069798995703829735122679020482484127209112116)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [28272977265654314664828261244526191854418679032509391026726784822353513497,3090490882948587684565194290041539550240493995747150626784604418097779592097745962,421299789930994026574320593099309025594759947992346676453446700326,3451292827680655566537910096762429477900594744486527391750076079328666,28272990822968371155902886810804072188212025164757375692627884835240594843,28272963859739332427813846808335856229030118658366354431480371335410929052,3451289524619260386902876453894615764337579262958713633141211595197853,28272909933257150410561332597014752120646919423085846525077512805245963678,3451282949229895739927564986993243309166370612762546254123639283568031,231612120100673533953110899002208403003342240952853329058400631149107528781216,1897362869031346102409803736820827784015823979186641496794864194055092716157455777,231612340916116710848569020526241049689426100920374365664928687767484766277026,37487819466748268170659,37486108081297681337764,1897366487864717591789389041947304221825170203446502753207805411478803907613740453,37486108090093774359975,231612340956556630849294980218241572319955546930830082298739546489140181650856,231612341010570318947699846213847357951126884970115013664538676617803794927017,28272896438472467768845508997786354308934684364253109921829570925629984170,127330170330316639281070108066796594884789109064992385773463372102212700306538124016405931,231612120100745936756234798665184574975610549003008545382314631331642180816300,231612340916187468549066275465291052905914224734838170305821603708763391315374,28272963859735917684469796454000329559583893687835994750118582900635913647,20771693319790375024679627055877552,231612119777188730145608733390210829640176161857748209386918189221541839818161,231612341010540699865864229922456985833752702690548244841251073073172632751539,1897366487975846541322747828943880089980209082051517956051058789242497288794721716,28272990846016884637170391382812648603239997409788964677429250140060700100,421287737724022583570675906055088799343297834134536048273752247749,15543241093599986460673548349868082102107939840156024410089177045359454805247575117255,1897368290821584440389749992807086105566012105991007579291423245196022665347780095]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 23505057053173503538565691774874600876113470528988366841434234207230143756837344182106550967801019208158770779390058571904039813902714147875996598970793600955683108026227702866658324061838086495164643810345114403540399851319520249554563610292443186879308834454694355916275829041883697855405988373378455993692875989911156562962053206200578046531897615278225230521263479964769456540120075042126450069926934697451965672133070514836084894058970559681234784217137862977043806152613263088456601760229617441114244063058278142501366981784904380744815037717293407491948506607062005114553007306495468974416936695457713949850362226239904927412407592947542292918338322153061298826410434831497847628857567198476183684978933780927964176825480016681196189107908874263509732190064422056036588518983644111703228319002075154428909936298048272830815992871712620572474888971050877153686656211648007348600093602491545532622330755956621387640263312138477999611887071321008004029475712924614083957854979748346811125617762610067504694291578421611487608500906808287533010232796018069475323500323232322581268293799165037170840343928233712165975627544675782193141729995974753213960436336545427914781702528576687489576484006677438175178081250790503738297847212939446181776274946031779789448290267607368561522688189749350376724379420471947548264132193673648535496361456995345190078851541549867828275651380529055820311536659572359015899224193774273479283341299098995989761234767070618405544199971731396882494038602322780651594564647657753785612578312089197450121547669205811446600325839270711764424518084570577905938093707024449308713468995854615436130637726616375996660162229328824897871585492488985988705760161668934498491936005520621941437261875631429036172129250719456821832385599226488340270215885387323476541901782778464008178517037242811353671842684558424812492603960389193368464451339902019543095779876958393436257236615169185556124817400047884568090001430732306261673879767065751493625213684441575625540823908239824880493167345571617460781129664713114625317918045534728149433950956263511822476650867666747790076088969135015792722362403046182813406295972256530220544034825303590396602351798810766502729612701833639727591889607688943818388837343380959062505008176831546954873925897393372051894630649684035080845482774753632998479207977493448667916454599050809090200431473133195007865819273939920074040429548012017449245993265739748677081552029315179342086516296442944521476476485343553926251747269859342443698939971578757221715884200277360441698946672766331229865481364183671333379584356598156432135982008044767192919746930304108174223812644477553452798135081178189599583143616226347216019081738945525299389633298636290224491141867755602573171519334439650016943580493455377145075992855020816436492992511442227351976479066360972692604471111859409916973470494233582053821490788065491447742742507909344809189136496327072186232646903686936292901250042798335899715900821687746254456678175405278617471778937421371368861692770945850037400151737876746854508908480959123535037809101032)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6277676487720859104767254110530621455324304083031623126820]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 293 s31 19968 (Replay.Compact.unpack 293 19968 737540922483101474530376901283736712556682958334434197920924950745552977549599817750822926924028875212899046298304173255260449763911945689960689233281095294549156826042020111423464023810233238522404381234090389464624637796381030238498589951944648998983169210944615465035698223981617587626537708774014400045882315770649415124220870738651332267737603156868138195805847055078158065361487089451969870419242499067924556432750228893758263022322058954174563561099733445850671525799358993099669860289393212300809117698588567243678397188211148756677295849070545363554983221248699997530258245136804927484216379257393378921954576711343751031663660925529123249979736956404569597995267827483824774715328101883583200333600113342604253218860094781636626305111557746174353920245097837139157852365698741319755369785559376281283785239938456052961475602655044474491484966427959867247561238896976438142628708362129541353299341985653144558405477857647260145421411658687310209599269708646970111984255687890294507401822675261041792544157560937851067224552993798567440158367935300578084356686388814133530373420444772544956269472489589340690387334570267172349801260202750468535575041165953329672399019118654136608137750511047965654074118644662023441189587211131414987602176004568874354425960765362832965351039206610343071409588205422403374614957468066337412377280529248465588453978844260227522921779556359937193768497039900723246305289134627006410656359908196455657207248659021171282564267902836179507058984282408323523492182926079606183718976372013669856204097912107515117639219348381999481723381595895555878552795607739988689876235277056350206178219754816489284766858973372335851584980034910590844717466375422732)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429855749222601012732396198715473554719927176302519763599360 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20260
  rw [show get s32 20260 = 115792089237316195429855749222601012732396198715473554719927176302519763599360 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have bit8 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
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
  have bit12 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429855749222601012732396198715473554719927176302519763599360 : Nat).testBit i → i=29 ∨ i=30 ∨ i=41 ∨ i=53 ∨ i=55 ∨ i=56 ∨ i=63 ∨ i=65 ∨ i=156 ∨ i=159 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429855749222601012732396198715473554719927176302519763599360 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429855749222601012732396198715473554719927176302519763599360 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429855749222601012732396198715473554719927176302519763599360 : Nat).testBit i.val → i.val=29 ∨ i.val=30 ∨ i.val=41 ∨ i.val=53 ∨ i.val=55 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 ∨ i.val=156 ∨ i.val=159 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
