import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 110511187435657) (leaf 6198790635083801870468))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 97317584773257) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 83418980840614172431630340) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832447049751))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 6715326495144419672198) (leaf 7896026205551489900678)))) (.fork (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 101715631349911))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 33537051025429))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811))) (.fork (.fork (leaf 105014166282391) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 105014031999119) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 35736342749213) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 53328528793625))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 30239724199971) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 127005338427555) (leaf 6715398561535624495238)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 57727112241161) (leaf 57728185999397))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716705222823) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 8633859947400709554314) (leaf 1417261))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292621)) (.fork (leaf 130304007577771) (leaf 103915460059301)))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 103915460059277)) (.fork (leaf 130303739125901) (leaf 130304812916909))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 97318524510375) (.fork (leaf 131403519221931) (leaf 105015240155303))) (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 131403384971407) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849681) (leaf 132503030833297)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827363070096))))) (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 103916265447603) (leaf 101716973740197))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (leaf 103915996881045))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 105016045559979) (leaf 103916399583387)) (.fork (leaf 138001394393259) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738221912093) (leaf 103916399665325))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 9371810785588483047582) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670172895966150788) (leaf 70))) (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375))))) (.fork (.fork (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921869)) (.fork (leaf 59928551710733) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 119311307530437))) (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183)))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 48934106603545) (leaf 53332287348761))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 1794139)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 138003542139083)) (.fork (leaf 121510733373595) (leaf 122610245066955))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767837)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 51132995575837) (leaf 123709890978005))) (.fork (.fork (leaf 123709890928845) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156))))) (.fork (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451415) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690018385) (leaf 70925010329689)) (.fork (leaf 53332555800657) (leaf 70925010313297))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025179345) (leaf 123709890961569)) (.fork (leaf 123709622460577) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)) (.fork (leaf 128108474179749) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 57731273498665) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 57731139051561))) (.fork (.fork (leaf 62129453998121) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 8855486620552901755048)) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 67627415068747)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (.fork (leaf 62129856929895) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438324327) (leaf 69826438324271))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))) (.fork (.fork (leaf 70926084202601) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (.fork (leaf 132507191877809) (leaf 132507057856721)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 64329148571733) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3482023) (leaf 3490053))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3211529) (leaf 3293449))))) (.fork (.fork (.fork (leaf 3211535) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3490065) (leaf 3277077)) (.fork (leaf 3211543) (leaf 3326231)))) (.fork (.fork (.fork (leaf 3375385) (leaf 3424537)) (.fork (leaf 3473689) (leaf 3490073))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3391773) (leaf 3359007))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3178789))) (.fork (.fork (leaf 3227943) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3522857))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3391789) (leaf 3506477))))) (.fork (.fork (.fork (leaf 3359023) (.fork (leaf 3440943) (leaf 3457327))) (.fork (.fork (leaf 3359031) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3227973))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3244369))) (.fork (.fork (leaf 3260753) (leaf 3293521)) (.fork (leaf 3391829) (leaf 3359067))))) (.fork (.fork (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3473761))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3375461) (leaf 3391845)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3359083)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3375473) (leaf 3408241))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3219847) (leaf 3416479)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 11543863340) (leaf 12214951990)) (.fork (leaf 16107266160) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 123154966773776))) (.fork (.fork (leaf 138548129792016) (leaf 95667712540696)) (.fork (leaf 100065759117336) (leaf 123155503644696))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 95668115193886))) (.fork (.fork (leaf 100066161770526) (leaf 123155906297886)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 100067235512366) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 123159530176596)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131956428636256)) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (.fork (leaf 138553766936676) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 6] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 63] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 59 1 [58, 51, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 17 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 39 3 (by decide)),(m.bitC 39 4 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 3 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,46182978195470,151736094461967,81369497767952,327691245096977,362875617185810,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,50583172648987,59379265671196,59379802542109,332092513292318,340888606314527,464033908625440,393665701318689,464034445496354,393666775060515,94567933251621,94568470122534,376077273894951,499222576205864,376077810765865,499224186818602,57720213548,62015180845,53959954478,62015639599,57718050864,62013018161,178140481753139,230917039886388,160547220000821,195734815412278,178140479787063,195732665831480,459649822396473,477242008440890,512426380529723,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,398961164933269543421546563,58794086468,63089053765,55033827398,63089512519,63086891080,34536232497912903700554,178141553659979,239714204815436,459650896138317,486040249208910,521224621297743,459650894303312,486039175204945,521223547293778,450852653797459,521227842523220,486039173369941,521223545458774,21745864792,25503961178,29798928476,21206896734,32174977212080062009439,208931102888032,195736424386657,208930563919970,477245766996067,543217001664612,477245765029989,490439906529382,472846644777063,543216462696552,204533591281769,208931637792874,490441517404267,486042933760108,552014168559725,486042931925102,490440980271215,490440978436208,481642737930353,34536448719079703908466,244119770468467,230925091967092,244119231500405,512434434576502,525629111111799,512434432610424,525628574109817,508035312357498,543222907768955,543220758188157,244120844341374,239722258862207,270509660278912,244120305373313,525630184984706,521231601340547,521231599505540,525629647851653,525629646016646,516831405510791,31947657352,33021399177,31410196618,31409672331,31408623756,33021464717,31947067534,33020809360,33019236498,26576785555,22281818260,66311590037,67385331862,65774129303,65773605016,65772556441,67385397402,66311000219,66310475932,66309427357,67384742046,67384217759,67383169184,60941766817,60940718242,56645750947,302267762492004626020765860,257312835670181,547622564827302,547622564303015,547622563254440,538822176313513,538822175264938,538817880297643,279307900653740,279307900129453,279307899080878,261711418069167,261707123101872,560817778692273,547623101763762,547623101239475,560817241297076,560817240772789,279308974526646,279308974002359,560818314645689,560818313597114,552017925607611,552013630640316,25962752060549764190518612958613694,25962752060549764190503218990452928,295012731564574974149791938,196734912055399041382967610202922291396,2525699939344351588941450088646,25962752079892577304352679485509832,295005647204103767823323339,251482546378130106297258189,25962752021863695240977312612389070,311907879299243541086212304,23909610725211147210961,2416152787,4026765525,6174249174,10469216471,36780085465,38390698203,40538181853,44833149151,3490025697,4026896611,7248122085,11543089383,37853958377,38390829291,41612054765,45907022063,120959970414832,120959969890545,411265941475570,398071264547059,398071264022772,411265404080373,411265403556086,391704363136410020340699383,391706724319651455163306232,31289353326164871090425,33650536567599693697274,33650680691583862575355,394124871286943072905269500,33945864629959086248189,200133935993086,472847183614207,481643276636416,468448598135041,481643813507330,472846644646147,481642737668356,226526510551301,235322603573510,508035851194631,516831944216840,503637265715465,516831405248779,2525699939344351588937154498828,2476167837747515523381427867917,2476177510334501902959958921487,257527913381994995692802321,2079965361398734984301899256083,3179184782133857213496648732950,110876397847,29856974723800339790458176694391064,461828554846805744978694426,2476177510334555939557612818715,494455678061052546466844957,24339961177118580614623374885425438,23041778044314926414897535674814752,2367220645020199975997378335009,2060145022143449308805405741346,2476152119350389026202514690339,2476152119350389026210031046948,2476177510334592010144664064293,116243075367,301056917940763964056211753,36750364204313750999339,20771653705709708026163038458679596,461828554846805749273661742,31288614639056880046384,110874038579,309521760167592166357209396,2436538037502888989452999004469,308311653576219430940381495,113021522232,478750269027835068952154426,484784271504135513069195580,3819501137640591678,2198811231504886504404969623872,162185370026511246986551563982979010881,27747218134252147839299,37783417958417406103877,170161387127468202615645079795671437643,20771653705709708188292620749050191,470277161668759962972721488,67797605706495997883648211980384342356,3070244840157428127491185906006,2535609513438380735319826698585,2416744297419774144189433155930,309522645683402684265075035,20771653687573164220604610439745885,24015492190628864552925920927945054,302266581756288517379789151,309521760167618521347166561,309521760077484981921517923,309521760077451992008266084,170161387157184808187556202357419348329,111948763498,301056475002715806500065644,309522645665370692764242287,2535609513290716715134036709747,170161387176991852063163601292348789111,37783526058004213338489,37192671763905632932220,3783299521305122734857978089859,20771653668229170118764887961440644,114095001989,116242289032,284125610047548079492993418,295012731672674566863458699,1881880445346907620353327534476,309522645665377284733538702,2535609513438380752900200042896,297430878405763610013012369,309522645665335495506235797,2535609513438380695726400180630,309522645611292299977789848,114094805401,304682365432396756484657562,304684728327017047777120667,307104350853677382243488157,309522645611314291016176030,555392668548685884668290331002590109766048,25962752060549764298607202233389474,3793203039553154298817187156387,308312391481982579375968676,99062550949,86177976742,3080073407070967122474071757223,301058836456188620449812905,70456386216624323759461067773664432557,23041728506159402222755218484400558,111946928559,86177124784,115170382257,461828554846790351815905715,479948568225676996370370997,479958604479581744309408184,70457359891139638563532955323616924091,110873776572,86177714621,115168022974,24015403004544226530929624579445184,301058836672297609680687553,22716853402797709424417319644860867,22717170333583424789525594194350532,3783299521304960605267365433798,25151445798269497118827035401425352,2416735828444972180940004954569,114097164746,2535602259293131190784249074123,195868859424670205243167180,83492639181,2773151319101256880726643184078,22717170333583424735482398665904591,3783299521305122734856098255313,3783299521305122776637540635092,3783299521305122741453168021973,2773092081588683954088936247769,3367345621852282965716307153370,102821302747,36749283285420354081248,22717170333585490824875045145940450,22717170344465971189690463112794595,111947452900,3179160593728676871368181158374,309521760167611944681116136,113021063657,86177518058,374776154674522877107835372,3070166259093691429063660081645,127895220370994013727906730510039206600894300590576,257527470516024240295743985,2476177510334501825987165655538,114094019059,113020539380,110873252341,3793203032468739777818263032310,302259497341767517918794231,461828554846790343225610744,2416716485041508486718147039737,696967412583903376551116235834102146798075,24015403004543193405155310282772988,16876856554859709451751321611014653,4209129124560900398920001327614,3793181271361012626553895588351]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1715396846644749720054037299221952529796834884500974487918155716414984645898123010794499629983508770020846544619667115350193310177112394781007187947414194674686897487125029343715751115819466595432021632157736108690325530507675443678465622792142820562646783855378735627628355421166389160127880216849210337498888804898251689981115398736074663694056237152544014185396222978310127626933859578855441942272091446194388730682150896347392400797159876546787276896468455039056650693758745133001137408364906646736170638089830442539585680180007207651373618613666372247708713489239106134432163137752648003083655741755903707202021231061318119812448503840612552522085775936823275996095573211576743746961024094782878080724405800020281942234347559108011682247036023817921823320092001649073652337832849015799421116591095767451686381852888327513918120688338564136632704316855944683780341936205373529693275490098099895558896710915863328121917599419922303420113120408517873036697026184547671535757795625119313462484561967386025158529491911470221163819015377192828964605768450899251772607660320244815184804803234890571613439605729410853214145221700185769838647175991542703861293641036411340278891773708294258270796710919954786367149866938831826054332693685203614057858715706263004748092024619138897182815009619007572538647628275421412245614910991206164892616233306575126353059510368219847690392389516521905558108935856624869328980623098536635964991309857358859665867280250559295491125681313054623931215574396809011651890230754769318997561787821840432221498910360120827971013708064158303202909955661597323025487339476377902676946130087561010413562008040562633965554149143182394187354061713912932727510182783614312180628077733386751884381736135083824348767183222815841839497540438506380142744834693302827449330226160743688294530550765784575956443104142431130932817946752471688732545388066230336695655869639097022479697248838209502345243519713630050655327929437527737670495901948422531299039382053916714477815303255054895238017877037206488740532795484189641838824200745798988224734833683642646822706221640644993816250888303707669719694443262890623446895087786626766663295413752553406109938221941562943769049017604223293245427090694370267211350233518817067744787369099777279018952163121005811376339659715396829521387837510603851875915014901026548136440098638743452779554319339588937835833339993890879906873170767651294138570585655577020501961931516716348303818827487487251998511749622079928832017887887194538758297599868527362237469689911868498939420345839122401315199611836785636900173972444931270113042111840920842994800249269943815347060265210379327182962040283487458246866251986938324296270410265486755113739950260685728210835075165188763279768615080657720456468507063187835048834854363871261687343112956800533797438802820376085341801062251212349411703918283628491226911079354240904227590990745915914719413006820537678999213954806176943086061504957030299147924413690948912385310058295999184823584395852574102234967029230688481034437026158212663369052986031286613502217606126640613508269058997453708601434052692261662935364062098973571044632427607562776437849542597886055821347224520699407907441756712399703445414770045689713667050635310175534170823389336766272284117320279663757169222795913336350409716273551647122501567155619142707662909600234718654569288600843107374687708870707090738752777107158749006860534713743919867392214848081714602433001565400776388500617839215050173541415497500485046722255162932498328261179398027659216255222651498424800181126597022321339719128818010664161485687397240506357749801745417667608585988937462593948488891957676215934703951133563455609532948305694847704198133007797859817498132484502351789764777691201575145314309551087177308845866471122614109355580869588213700595368748668235848554217861721244290426181508928353750915885845916500102189869960060019928285922770316638009587931343160946499897413734273350105069765458510572564370609623157621155950268410805403816080741691296173329114312211569586829903657886697645824281351114635765234085026551858414439360716226125158519651902239015518639714743828852855087757056169281584546325567426102230568016194743385574290170832030956883845458104597413737939978614591259243622207765986899530462240233700440938522069750783875478062243793898850118861828641341571648229572698321008178732131605581114900482)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3080149569840360739476367479297,388084079850297972158829059,34831632655246777520645,111949287942,297428516934256594264887816,374784271350003903954096650,3783299521305122770042350178827,32470161148251430588941,696973397761173752458366480077895551160848,304682955638110932312691219,304682956502826251099476500,302267467254038449236808214,20284846164662158320711406885868057,37487062721259958669851,220050178208687569570337308,23909772878986988360229,32321614270791040504359,696970071039894946381681397786508253991465,307104350097061633353290283,37191554706249824997933,22717170333583424789525594193957424,85080896402675740690495679971961868850,85080896402675740690495677771059335733,374785156793719442012574263,2495988175674329233449801355832,468280382616925646485327670351186534470202,2515798842047354642153347093052,2515798844408826149152988467774,2495977296670424689204506006079,304686056907077653920354880,304683252407503299255603777,2495977294456364983228997440066,2495957951495839348138069332547,2495988176117267398141362967108,2515798842195018675546696323653,170161630595621283012986670386465608262,170161630595603146468784740228273148487,1393964077839299844716852229440215732589128,170161630595621283013148764788678857290,1687964714027935174759746394394301533065806,2495988175674329365391196688976,3644650234838908650420291539538,30108185147923100734035,32173968282603196322388,33945288098829449794133,26861594246142497985110,34535439789602838221399,31584104822205959606872,29517817271173190390361,24795162540335207420506,30107896891158669955675,31584104822205691007580,26861305980577678692957,33945288085635041661534,31436639013189729227359,406215605132538870822867552,340930363831959589640278625,442485446296811935570006626,360275538129070279925764707,336094069753274360757031525,319167042135229309839872614,272040779628476411782599273,253902021312832249476518506,406213243949297436000260715,20447055909381214459805556711232119,2773092083064675681564833223288,67796956609947007405797159546214552185,4090301392622498481251604566652,4090301394983969988251246465662,115167761023,115168219776,4248692427096181505826641580674,475112864947218479671546500,475123491568991181428036230,484794307758040261008233099,484794898125908214825685645,108727407247,489619974782594029768020625,489630601404366731524510355,304683842775380053729350293,304683842775380051581866646,304683842775380047823770263,304683842775380055876833944,304683842775380049971253913,304683842775380058024317595,2495970040015913459524428305052,2515798843670668098640965145245,2495977295932266638691945419422,37192851901291509453471,2495970040015913437534195421856,30255578934535570723489,34682797512225863111330,4863988756925354661,37191770905423170638504,37191482644260693349035,37191770874636845060782,32470161148247404024496,295012731564541987458781873,304683252407503308113973939,2416697142818690463010056737460,302264663006639271734514359,2436534410725430145565474788024,2525695107773648276458404778681,2416739461273719756116578144954,2476144861072528324441068769980,2495978505301006300270548619966,2495970037949571827925086245567,37192960029468036305601,167502525477800362327216208234809529028,167501714003133503657417277500653703878,302267467019820483630142152,302267467019816075650634442,696973397598874853089400212283006481109708,2416735833167915194939288752845,2416739461273719753907621892816,304684876135376720401666769,2525624985795799388758018593496,2129510768264001333967905723097,2476109802223759500195002421978,308312391481982578569745115,264782796933714012697236191,166172485977601756558102564550025908962,308303831273901288814613219,295012731564508993519981284,2495988175674473489375365567206,411048357058066173695496936,166173297343346817027320409715485774569,308312391481967185406956266,166172485670591416561234960056685761261,93547345677044850326648636573794429400698626904820,304684285551311819914482421,229723652998950395410486008,24339961177118137820708011818652411,29856974723800044570495395517993724,309520579431788082558931709,304684285785505582305645311,32616654085183168975616,2495978503529758449277477982977,304674986644565520563868419,309522645611320897482625797,304684876135352544301814535,4107742508908417800,2495973669155005983987504911115,37045314008291889779469,295012731672674566862410511,2297893588806168727225953850128,20446521034649104544788236761699092,36455018197933184127766,1372175371153080703493960791787198228599576,34831632655242214118170,25962752096817538851017280992875292,2495950695136458029046958002973,309522645611320887280112414,2535592586705766480249178592031,23041728512206245164304390127391521,309522645467170511610942242,309522645683378491520422691,28042438110221288936229,3549179592655147815,1361287663909043520254777381361671472124713,227305653569584767202825003,2476166622032429292946103636781,25680714168521618854703,290167581445112009000784688,309522645683378489909809970,33208084954392925541172,2476146074573644942872926819125,67797605706495997293460516603259196215,75439313720,2416720116099134423836301366073,2436561009897618968197820126011,309518217906306064357266237,1393965407310526064373000257331694516704064,29856964820279730287453196325000002,301058541308287839143498564,28883300220580402643788181124977477,2495988178183194656808311329607,20284846164662158320711406885376840,25962752021863400093087530717975370,34093618750726335107919,11419353725659787766375062029139337521085158225,170161630595621284340575679587156890452,4143813095423578965,25962752060549764298589608973472598,273244834714925284021343063,23041728512206245164304391738004312,309522645611314290210870105,2495957951495839341540999566170,2080011867345974132072969990744461946950492,37634727000958949561182,309521760167592154277516127,11151712112846476762879224931976175824953578339,25962742176372263129399068762051429,2495988177297931076452812198760,222466703393909317098967914,304676020545159103629890412,74445774203715787254945616538280203117,37193158115275281666927,23909772878988867474288,2535609513438380730910772794225,170161630595583799228398285275657016178,32617663014660034663283,374785156793719442013098869,3070240004454149668973682398070,304686351280335111942181752,167499279777223894233651847052773954425,1383073708244919693518825412260563230987132,309520579431856254428025726,34535439789602838319999,33059303711606328693633,25962752096817538851015077942563715,2337456890013122232409830593413,577178715886279451109385750502753301631879,19797493857452180447155474391045003,85080896402679367025142574303210148751,443686401555536114834609041,2495882988058697252409719002003,3179178727911263133164805329813,2416735833167915194939288621975,2535609513438380717724418380696,2495957951495767283946961638297,24015403015424706445376282373133210,1393964076865664942282054576873700371338144,2535609512847994848568916415393,11151712112846314364934975364545932863846323108,25962742118343085810029934066701222,2476167837747515523384649159591,25962742157029450015565003040396200,3070244839271966386558696985513,23041778062448813709110373809427370,1393964077839329561323162190595061456966573,2436557382677474330519436202928,342142536692963524563440562,479958309151519384916857779,28558890586300848794977315641627572,2535592584787124941598610723766,24339961183164980600127596876305335,90473403320,579285906007988436431581652728403278976458865303760303301979673537,2476149696628070683185024570307,23041728536384761556596974963692484,2476169039441184532649277723590,302264220284781517201019847,2535609513438380704521687897032,2228552017806835285576793920458,361479445821741330954589132,25962742176372263129407868882031566,2357267556533595338971657311183,34979170576848733148112,8600751901146032489903186796155858,2476144861367676229619079418835,272040631477986096472167383,2466271569364566459110237279193,11419364616687829558962536250036376990144926684,2941424122671004531685369844701,37487819466748268155871,212694653870081251430629978591428776928,37488107906035924112355,302267762492004611255800804,615300976753017211059428764651775691264998,2079970197102013431823213237224,285334093019179959473771497,2515798844408826155750058234858,1393966071924771573855965241458823438144492,3070166259093691409269766525933,1372171382900482638013973900595817244136431,295005647204103770776638448,295010370201167567222084593,20446828043776928605511166818391027,74445774203715786664649797383481398261,36749301299813494133751,284125314881608709078586360,24014927624686742370886763183379450,257528356446190115056555003,357850307612056555664675837,3070196483124643542324197757951]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4436021783594574833940152439157030464617548251082345621067411269960601358441820997557975742006956108137894006254547808821461568115275780541049538851125498890640152491163507965520829557619741942602786445830079824048269178005667425939136658569031528246253382726318739806028728370118768177903535660042351073374058608943538312618320998502261057724905082638448826320137532916728979485315484699213077203052171943801985683044372619970817195096546523967096862913440724274329189102362923538030801037215008901474965438672756289239162388902833842521766020483112225433379708753970993298439296385481017399196262876187348835345913988529468613081317532281298220208803769774353393854883231476312007126078982251295885861887014126745931693691783828338179613352852252716465532887918284308388521860524196497534437782300262021090427187554193301893181050206320294859618397829649110778055554037640426454600227916250641035306905537282471431639884556278572189200134544072100585981142733960341657623391112211614513621310817425623090318583854958649420224463856586641428373405224902567992517825023612837391644613748137064193809344720385993477559342398241552132039974049420793786548276455744812084986017293800479270283870421848199466482146990573425463052924526723069686379174682466909537013696798026567705513812499394305454460707719565543932935471072261604332206171895254168717566305246739558089634118457773785146232812002527952876588793115860228886989111794903543441974331231428780655606416594380351121474327413459704995086373387447925083812776314033046585716768331143674760930270693143910456920989261802356404037377217594453750454756964723397289725705528589216486088143322469462931900176855945423033554243679067431331728397065698432205074893053858232645696831692409485022330695918128880270897881850185659112991297697341004653665555349473367816119374624896914296477066852232852354087740394293469786200324825498816233514623124205418283862369297078326045911467209867908024802468863560448946932373787056565576488778823832948233702771362157545940613435270848169515943730338922648902516543354532328167943883843152578206872051079013731954272157051088824070492119526834562480651599525380707144681868873823194307656410915393565721110923150425593879774171979123881754286286711537403915530784803057846089509093471595577870891619569210186055804135510422559905663035336110862499920431471445460660838005989297578418613268030924296392211127364297428179921437993902482709868143599757897408380062470838511697595092160003105685539943281546766460802073934647475587048799386896051092922492726890260189475409475284534587587388346761483568961475890990170282332284690463060030559814194362860666729857496854526932399215627870465174252129771941671546869389873375217773867567448390412802510825829112485742040963072750104997676509236289063213542671468333345551614831187062174983393312229949808894483655599834225502483663712243681331196997711923308534510916880370925266298649298991406986691909074643607658137875196908365368657071834700217418114653363064933506257498490481276617107446166797252311455510365001984445126498495573300007429561456766091244924021252589735050074068587721649971833580948712096176214744509659123523263353155580940262201523307508442286133997387306967824889833881925189403139684799813131681318978853468470527889815599490044920157583508341167645688693713900025892361365784291760427288935956755572689602729389488336523881970380017738705314392401111641638866567927531036618689592092769780015187314250586879331409316672562158862172754961184043635268466676735393147956435950363314882739991494055215351103387598307070620658750281860245257022407444349269066015371129651656320641807053439513642310575544465478130951764889186283849535711182827197720005561161086168987955247972194651183187240267025424752822691209741721739505371978051392079481495697045516417597733657483362499621806127624902784464102052724465199653184530495626247706882097422801741288099496307440924009056065237059120816058926597788525007826641536559794803097803740513147254928747599158776099631691677175608451841133650)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24015373314535170207209913720804353,302259202175828141595923458,24014927634359182107612508970030085,34388009943404070900743,281709381649664939238495242,2535602259293131190783443768331,2535609513438380711118757663756,304677201389016578637829134,4090301392622498481252409873424,3208861485036234814373688153106,22717170333585490806856248589947923,24339961188000683932649102191531028,253907698650631610280138872415893885976,37192869922289237234716,33797822254624552358942,276871759909884328860095519,37191897052389272589346,2386996253282290156061313078308,32616690140372225659942,37192960029470452225064,30698553024673011176491,37635645810052944598061,37783526058003408852014,31436639006588096058417,2495882986730441607110083875890,308303831273890294772241459,264782501767774642820322356,20771683422312475437643064277865525,309522645611327484350403639,309522645611279105838257208,309522645521233511772427321,301055737187024657055355962,264782796915679820830970939,3525793483957514632296224035900,170161630595617654317066467022403933245,2971186667866548685143282324542,2812711000024906160495431029823,167502524962756852166326845069714134080,1049896472307865294177635112001,2812711000024906160493820417091,2990941722028486155076035449924,24015492193048044501874462109602885,20284578701906152033814639065142342,9087618921352024811390322480583751,206050379892671439265848464571390039112,166172810535768285987940306368754324553,253907698650631607918955630976775787594,57163132643667681455728475384666264651,70456386216586847059251190246918001740,1361292981876127957943324530677765409248333,555392668548685893131951695983097139041358,15612209517943605191394862202922440310777484367,128617809089700860333219428829049656055407378109524,276871612173769171545461845,226095842306254599969641558,2268132247813176961412035646551,168832402352222969773732640813651727448,29856974723800044516414816594990169,304676167290359180171383898,1372184011135003729808121556444949096830047,2416735833167915199338140570720,691534862065506381993547226121776928298094,307104349142298525773632638,307104351141907758395200639,284121477454383237738665272,167502930610945297979428486383711163706,461847149182795861154796860,281713808976377404467909950,295005056854228226041058661,696982698705854903083654755735878830331238,3070244840157428127491186431335,35420847241015636301160,2535592584787124932802786137449,51428197183686360849957882855344826258263543155904002407535978,309521759915322405422929259,430393531643407235837728109,34536502762275232355694,167501876381252576642141181860091139440,3070233967941727076852239111537,2416740668871193653455987447154,3080127808732633588212000036211,691528875508913310793031386910261880493430,2525695107773648283055474546039,10385851611655196043942966307624312,3783299521305050719057461843322,960849276335010646989219394831348487276977704111641984,285340734711847580704871809,1372178028959777610399644011466661329507716,309522645611292308568741253,276871169560024181851690374,167502931086374726883041464399223985543,295005647258153567937762696,304673216315765538477184393,22433835080338885350795,3179155757435102593695609918861,2515798835995741524128985748879,35420883269812655265169,307094019776269566512960915,20203696714369596246749858442810774,2941500285440398139889424536983,23041411559657060924858603296429464,2535609513438380717723344639385,20771574470293638699976293981853082,170161630595621283013148832958399780252,25962752060549764262578407898846621,1053714924651991962367140609291533174364189976364357024,304684285785520993186747809,2535609513438434796092506740131,213351478877943934578174558548930467243,33507808469383043726390169877910957,276871759909884336914470318,2416716485631804297076852037039,1393966071762472687780312526587237726492080,309521760167611957567559090,309522645521213707139388851,309522645665370679878849972,20771683422316607508315575217427894,2535602259293131190792571590071,80808023480,190101509330620783361702694438570563001,2991069877462884628882886170042,85075865770817532749033080858889459132,3080101212807449989739816031677,2614665985904472213940546442689,1747775317402283200554601264791981019764166,696982702600533162111968560114199327708619,2080011867345974151421833744723301998204365,23285474029140240649479316111660497,20446461626826288306037889399920083,26043881735239229010377581404657108,2466271563903627561574280107478,2416697142818690463012472657367,253902021709162212166833624,3070244840157428127488770414041,19797969280835569518415182232163802,29856974723800339592247008747099612,29856974723799454220641849069540830,3644650234838854613822638233056,3644777174263631538324915099105,2822581878899608025295053919714,500938849048116288615358068207961026205155,24015403058946036005546125238113765,11240250770731791491196903354111792181539968488,3783299521305122741461758973418,1372184012108608955541935725196977010251243,295010370147117773816501741,11419364616689127821365819249297364584050333166,2535573241236033231804097402351,2535602256193555731454431827441,11419353725659544327939798785445330353848718838,270822702007711306288633335,3525783811222792113366019249656,1393965407310684544879496657386447294043641,22717170368644487329777069427561978,117291216078102665422525656852680589960493959255547,10884048698696947291543224526395839742602647038,1372100923837037464812196194858901612664319]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13707040108478902249377125539315071174668643174367983525495346716832567207627511834426415367210392456369067989685893901667294568378944912861626336528450692565980532963720700650829145894332039476856933355830951486142363116940479773646842360790794837479114536655670140462898413793105028612932393410286906789334293111219938332462578660853836684756061754282830548600941049671647893245722663471607963269201178583543561549119448237995071491013462125361349488119361099182455416891942399509211025276181412732993334513978865122140277214171112847003214489394419395166685348456059218915173654228301556275663607122172366202468595308998018811240117172604426467638688756621685456001650249305689048074621496421246972021923346510677377733713771653640733170955217854969924564011970777646635645875179783067460964081654995921651841044031052270529736164984954673527498504303111476822506047974879537901503203557358165502082342460558475706251821283476017590017044702856280668545194648649100403019879088032417351529306157626609594783770941606161778713226753546595538518708698269938427444670417833983987741260595417782700796348026174084139426443336203074128777226687777238448102645195480629873834741264415453572220463693292507782221417129589983514910254757010617367167516181127071268352798238428462528430387804162383361937791208065048232311705774586108384170028340528012358781611553521684346742862994807370739314671532126128531039467437299226482859067048770214499982426031525380556020020530515243036663161389191431004730624064597567687362927835035170357751151028127089349600173767714524850018162870712519191555704094512854597097015699743797139622440670784451445251402593464592440988748996133423733054709000907439162802815790512706228585681251898133947257112813007391338894096108104307646773507907733450696738810434090469263275086505456187622048081139361077462173982768541487018990521803183475296488856487552610626030497341652071567654292147492284030073112396070443440579964365472380781435380485739886513929476880968897531295020565952290803969473115941316441903632523881533278004034139010454785856657903014386202282493851855465047324034283624880902434120141541808552161457050491776617219624425970603692216136677466523895736271686065137264436675506448490913679066495229453496325411734536972454497706560230392882884169152932888789951276298357375735908964646528992316911375554828391612924608685724160596257246757414480600209768605841811432984096168202889200093703838914108202260058866887684017647449806571539092293533919365583405501072751739346621603596107580115064543700156048734625061619986674919998596384383378418068524718096111958932059205239099111054141778592934796329824432703135237162710346683257921392590939926502733011628896152281980318977530637028646987509909445081951254176849064936742087050933659912515503736292750644780828599598103289111636376503445954829777450895778111872172556553051147909578978619008151032130244915494852380450153913099562817507438647034693340801907104193250069003782803144586202361777836636072107303198231815210960762138179197161941045306189511795754344584129084241797208516048077806853620187983889737249915307757137897529420912843494464169591162216763068265225406340844440524515883710401627342602515731650617267660908898611195996754083520569079884814979425051323883496108071701338859475636041271573522692634305344305125203833343194213470261639420326749968912997939934085257127550592023651799548382711471317843697622706147497298549375808832530779376225964750088954239860055213384081328616505354)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1372100923836958229393618255668100387182080,3892388151119561121088099456513,3971616313633825458681643406851,4011230394890957627478415382020,3922098712063707442727365252613,3971616313635122653723330221574,4011230394892254822520102196743,3892388151120858316129786271240,4050844476148089796275187357193,3932002232376693289884871431690,1372100924161595632552470349621213110867467,1372100922538884014759911474653856715118092,167492788653391292824764558666131510797,1053682764613514912757942346967929033128802660387067406,1372100924161714489304828113790145770231311,7871651419444433318794565232555045566941388774517858571793,1372100922538883994206106469809321930954264,295009779797226828402890266,11240267116250159430241372466419556529138243100,56377825827973983311389,24015492194255641885658020816918046,2208736510122649265711853344292,28558900526089675608296524681811497,609845823354385513918893538396324890154543,33059159596418252838458,11240267116250321897496965163632951124134401596,2466273990020326920764349257277,411052931922660649335395902,2416724952245188803124070225471,3070215825937757376390993778241,365111831775401148487538246,1388519555019122025789710415496866361644620,6277856101522519087083781590022318546972542710565376529998,257528946742000473761551951,29856974723800044570495393638946387,92080134313842812237534260714883310705917527529044,9024387426292149115675112204876121785485342576423749031510,309521760167576760308504151,374784271350003903954622044,1393966071680758657032170899515864992421470,308312833789489383155111519,579274657343784501690655370805927760746330578144090486994442524292,33059303885337755948687,7789277281442849524710684846331537,22717170333583424789534391629158034,696967412583883564673603673563082477541012,304671740017608549830268566,1372142800929027652585328480682136710289047,301050276356226713811818159,11240849744800909824929388557669817923999241909,304676167740719142908237519,304676167236186240122656468,51428197183691843666598126451743747399822067182353111256569577,259945322245334287285589738,30992789678531565876379096182626027,2495886615869173779818677671662,309521760167611957566510831,2535592586410618588263966283507,304670559425987830271481588,22716853391916786698027702912456437,257528356446190115055900407,421299791328791592791740766931927245164268043054243479713615877886,3451287890565460841891670708027357831602663224916848987091087649576704,20446778557613037031151645507852035,11240860612568760161672552449912460876661528328,766340587027802807248650646814972367789487857996797708,309522645521220304209155853,31436512846421143688974,2515798835996029754505137461007,1393964077839299844719066144947447260911379,36749967916137334839060,34831578539479455078165,20771683422317051149066019647919894,20447135142379431984483906030016279,2931578636846685117654940915480,2169098254481609867387779127065,167502931046753384986342963433221003034,256321348637542010306762523,1372100921889787465767367317989816073852700,8276074915343749669611879468177181,1372100923837037464807621402344018028042014,85080895838114635157125884663571355423,85080896313541645765621162123046721312,16414704314583192586710905811185851363873003297,128627310138182612593645093906624390137673543358242,33797804233626825135908,2495988176560025317700813068070,10304583244158525925768669290600232,19798018805684939746501253579806506,1372100923836958208839813286869954808026924,11240936866391437803280216880210839379797481262,85075865770806650350441064556095117104,1393964077839299844718474966420569427154739,309522645611285702908024628,2466237717670549623838492694326,297428516934256595875501889,295005499630151183516178242,170161630595621284341314338095766574918,337597330832048561228486412655002665916232,487119970629873277534989724598014500532376549315506622610849634123,6179752436916046246028108743025920699971782181100026238797,1393964077839329561324047057735503103006547,92080134351957096194388456378686211683769567614804,85080896402679373814427116549086615382,298637885547795384210626397,93547345720606310853578725905893341491659995486046,297428516988302005459687263,3525783811222792113367361427296,20771653705709117892517455813318502,26861197702846362195816,2476177510334555939558418126697,309522645665335493895427946,29856974740725743986942751649830764,167501713824836285716136063250355591022,93547211872565018024547782973017900821133266392948,70000434660652156631115068358940184714140385173895576223118315868879603312478556931173121571262699394,51428197183693305391449826942085184934797796821440680666470277,16876708002055585573992883529357192,304684285695426997520308105,25962128096456822802554303682221962,696982702600533162113296851814684260571020,6277856101522519087083781590022318542839409118172559447952,85080895838114635157125884663303542674,20446778557612594255219891671799700,28272977364398248769606351573861655012233455474728709730846752056490727320,1210124703109146198465070888138068388942963643525183748486755769602892328031296610832604075936,8544974934658963450168949928016429995690907438594384964629880947583594591234534326258659362019248,2783178150734872609399747319730,1867720087670495295930147485567048612583318037548813545540873566990479084504258525,127330048883912432950614630970063623944660278729126480501545019340554670965435232756209659,147222978281013822395585473327441355834882604160456689342807034279210669174242113120049151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 275965969610364387215367723654240702418809860403973279730199263101069928944739896282829831448682535408163852871124363468826050913936679954847947147304624567990471692384979099642358609943627912563098573526954610821817074219897790847683176321327191557167695141865716586653010097616484535040553083529494728338628079203276520160686191985806731577014918997235408464299651000310204818451057858054907418613058180289279893807748576013993686750246257658033584309593854136340796621076723968398100171794295324946112546824001218013054017341014013691969309841217125219976605434451275349072422857603552604178656483700064238965636753621137207475686946432937624855606641867315912293104228909504498283051577709096378567639367031428443719642371407071413980423597487744706864842211282963458396504903928860219110115464490858122019311280110520470535667205178234511249613630359197515610114227886071297417816563725088137119965123292878819669894342591430326463646429455028535287462581891357087037190619339021209272291627227390317408616351493622179334473520718828716675170776871478776290730958986601115563560237869991555640345815034666579606101981467725799234110479513914751271592625611518502140863108154033013512423569663126325574450787367706380673727635457910021634247208613762920649323652517201851373155030658299971835060232639286803426336552881738502726601727534132304883708459710764345967022677874650254432453996254899645536537197761087142580756429421020927920308046522856142141832773281285915373285896199859871809403595559177116966219486873907797896127206690758220591767453762080324378970800186029745889851805808503815660662367834027676278883791491902270968817402919542524475400439474272924556812888959044089351276745650887913793768034235289308600985914959987151990373243469502762180347152765775077705964024291483233298621060009910756018918084473269245684127969198421827539438668419106840819718959713960047855785899845485154234763946887267181506085008398000325019807202093318518021137113805821770975976868393416077500928446724538664422766142630472695425885315077963582761587576327810573255210747096951871363825529566981579843789581061253850724713012431904602505907127524190527641116032942789959387712618567932506879867160757771802016541448858176284058474666563490271884957160831843685986713181766398255410626299110151245723655592570236408962588099663762004883468733173161848942507436295935200346196978779609822972451757872629757654611160262892316265149402845969067592008995006798941078266217013418091586909591901446553428195656627916855990836125996555450514140040751674679916694892590252276759715090296806955132594707716045665640884264725916719354114980767745727200081148099591663214786406706631493416011334020087561856061947666536779040254648029482942577767124730365301864264612108937345733689673414492265786313576159858682668108444020706211184058410733799529603650344563246666193540842196476123942799785714538477869288752876709043534235256975361452452431469768445086787160712921912334140504083670926827214418120907543917431257682498702664794422367465664146212423275760247414375067875351525381641500852864014454146213505676237552040581017308411079040790277095975474373991823187206278276386419364396881766510913888139349261114872153139095778459491391570138439896285896301165245583445660644826076958789488925895850447643090753795538082588225788550924761428019085150343329759834122038714657507349103350743997025198098108260630068152648170647297092000750636291239572294118)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [766339856142885630747531912568730677932866912132176373,304684285497237827053558262,22068380863840977474162800867187195,276871759909884330202274300,304684285605361614123309565,166173459780896683451999504693614680574,2535602259293131168794016520703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6686383095493752289191022932605935856349139752412352436225905177612853367013623371380885764626680600029664589426516798050099456852158387864681853458123896284651280652696666840430043880369850782739954062828368608800758565348731826838146920999631558255463389486789357978571040644574240907389321022539118368696195367452181076293508455961373913480516853214441513395303547310399005473038660926538992851013682948425193370423338202982089609088432339425025761674680447655230515759869312205755462358327663476873346213421856457926309996502987932115080315837968652285176656122010990523328368712000346598387180640773111471241351952219876669113700348967092714958999159156772124027662033803551155536394255969638665091683387513252369024280811283153814333328771501195054671276604166495140351945963763709432012952768280946556403452214437735670496933220757734239786957420949674191641495388472251652443014043550553789804922449963816895623696110860288788110826953836980065841709035815010373839224708490304105040561930555414324129817438326358671806967841035092624716564036378820792038210233134568975169711967796281529720454106530620095988186704593783263531630813902463817949947957305395850186267344161801721181502601103210198176850806293920717458778720065463496976404686636463959458452880552698797808655075868662638904090627664585559935492747633381088396071522626125645729738329974079496166985371606905830191125270503453196597709433707457237011746449807555895624877007625901600863338816093555571290331213481400200008621189062413305992743055125933449992898388896759588499594152438440088417165811788177625372793019811413282733172474787490571425115472687284834201669143665383324291408507920200628085473811646302813263715202863907358891587025898733597572507194640983127252424368177281737240572497665890954690174355955701946799323589545621438142793667376213184413724369893063974353997254990216194671033268463432201744320787504221298407188116346970613650758427262417125644213230451342237562002789813999659564284823267033852624907542097663739755361477376024526311039906426391494962029142006500708259958275202561225042738275943972247420409862866088608939726388446442177011092813333960149776384978634898899976641150753381631160071295061564163583976379493366769941805730105745257382722496166724227379094519880745294792258579116984919007260058664035944973664933742504590934581079070922618173031479770530495566285594648517344176459836473944723089498321782815031465056668775553070910250879329154874934121122796092172137483082179306425743773609337844686386157761268395187504970982033266500839054121932201721606675940833540523112328388582606300495310927418945016173324364383184424315331487197972928037320853085632340188453491288334862485772786660215012068320)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309521760131525973862291968,170161630595621282569688248511039937025,1372184677128245129298593482808141392255492,170161630595621283012410106280069175815,20447135083134982499003850253277705,1881880446822773258033431026186,2535609513438434789498658200077,2416730996874286876269943757326,6179402196812718409174190627740796195922297394580117428771,73925329441104617363464739401884524539872701264705601025546791,29856974723800339592255804840253992,4129908223128780206446996658729,3783299521305122776650426030637,24339961177118580614634365438302766,84415146381855834886761147115072166450,309522645377118313494059572,37783526007417282206262,103771166070794990056557649614622456307705763469886,301058836564314606005328447,23041778053987071111786897221491307,605596298781520041956180066091169078738343571426171482124526492269,2535609513290716609567498672750,2139382854588404916955612617327,62275028781869019088447733884355913531386892210913691420072566,32912919032622482004601,42188219036890206949459290576483502251130591890884391627019659180859660926,170161630595617655201879564268521527936,28272950399510044867808064751341851720160541823711324570770266173029128935,24340010744287881575528233358891753,29856974723799011120373950611495659,301049243176385011509762801,754366503756311571215102591703359584275607583413115643,167502525319324692124102191981284432703,421299791377870362946141567922806977801803742669289747112461769673,170160981320802880477821166983538056141,2476164204180808097878546815950,304683842901518242260327376,19797969280834093634738913020615633,38874464198343089899346494337176000417702877235774598448803647410462825429,3525789855851890149130914536407,29856974723799896996555999982033881,29856974723799454148540266781776859,3525801946881189971848659770332,1372184676722210668497837236569739469134814,2495978505301006300272696105951,8632032662754649350381292271276758587537518662705782496225,31140950614475461434338,34535710009978527063011,3179108607999863956860702333924,11240250760096993880087436987115128047416777701,28558900509164714061609924083751911,22717170333585490824870647099399145,2971186667128732985183248456683,304684285785498981477784556,2416686261453242204630790314989,37634745028551598250991,309522645665370679878851568,308303831273901293109582834,166173459780907564964967657078699662327,31584104822205691108344,3783299521305122770040470871033,766335836433808616182557345210467535183934344572705790,628647225465131791152692932456324979818844078799779209570616024063]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 73498294643534735872586864204441970313130279022759825370061831370920556838186584959166142735136192049870974462829953278157681515132783317029684585673198555253044339728604649632036383549949450970076134707103832147056213864289207460589023213990406892369450199557290513314006053749199531176243112092464337680842816854727363125023368476888418578128428526430827156080843450397107211844856595694195892220243864883603398743287545033492461642497371617289314481087529470822871985898539258283833883793356263324424265310541940919368924702788461770183055554339513399965152838913955426207568864675332691326860106690300083385993058875570846817998189863652819323782682397775475171623534606682814024598443610285210038595067812949275036706443793324684416392333682000139376376026364068780713742407134216909794577462040532792580875400314591863053231073177177036072281695261780775906686880430577012762431660349090861102609669669897260486319810800696892209787230983926442454587392439651116767727373129812080518832888213651672875345189058748281870727742315040509736854187376754106758402950755291798041914516040165446941088658972964356473028837534395411732225301197429393993197058532649175182804045141188204276577234969710076008180181918480636211607892702693766403105016472521922334872901701945976168146853398860442019847938937359184042916555976074961857391762776758110990925505006200370385500489861147719590208376942160510854110964006729559237404150416258296062509928197175336181231587275469671556685032791838943112125671909033332998156543221212134287949350392989787180260004819822989854543754306910214840786045354573877767807541036446453787201603573408276353101239761416260435193967328051532787594406340796581296037579909687458985652152839629288553365371451923734499460663363098292142262202378145601073503994064172920040938485105633042452527565316685340463574080957502309238994219826387685812275129762532320203154832318348005990403529638531978022536587217770278366453158715922000832360525042108202121013492071647876360902089039055023534813269981212348351660238438486828236596385463144185461158086152189874571440889064779265707983520299168485850410427758061130059376954550638154528994041285354465312223314494527081530662655202532064919725813831530884363801720775774825819962826775730299967123421923846935608334399653208335958970805897672789358815925429453527096376586605343437007704633244864598407596925371646367704247152707623324767872892012053431211489020257536986716938924746935063406877074365403021042999629476960404756176336799656340028322575504361634156824191042803095797376294965045171648175826352637217468057640563574202216721728007640389203509275946393772027484797825265812784209586357277059373378616696404921111534410785711937207232553769379703083543815456838148750156240155328010655667921811834618987051946602134164189774920269731708756782931360125110082844015242784091195559441449957265470284318901007141540399001305337949361017692144248777062890309211661208619554138647496378332691886275949613492966285862516763865884822423553600799436)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11419370061207728792454024699487571893007817738,11240936875031419785796571881462907031863041035,309522645665315703492353036,3070159005391055660314035690509,20445897040322981142297881524444175,1372180687415907877880645156715082214644753,2693854246192123169167184010261,766339856142885630747531773915814777082053674713127958,2525702357048308772608301997079,304684285785520988619185177,304677201389016578637831194,304676020400973540901657627,20447006338579084751259549891435548,20446996437478393301206022709713949,30107896884559181421598,20446530955096003778056509415889951,37192960029470448065568,20447006338579084643173158834543649,275659882268902548737268770,34535439787401395215395,290170534095326230542195748,232139881090491989481659429,20447006324071089364082070679591974,304684875054328091879283751,304676020401039511599324200,304684876135376720401669161,304684875054394062576950314,304683989790813713520270379,304684876135323943843535916,304684876135389914541202477,304676906024916626938666030,304676905952841440714693679,304679561815565315131972657,304670707306334748323224626,304679561743490128908000307,2495988169328000788929059363893,20447006337370896909544837690563638,167502525477800362327216208232658148407,475145037978462050914016313,489652147813837601010490426,494487851092296117709315131,479980741256920567612841020,37192960029468032146493,2169098254481609845396737530942,166172485670591416561054809473175428159,167501875915742387483207571125558451266,92816594907349483565570726952387849463912111414339,11151712112846314364934975364545932863573761093,20446996435060393925841811540417607,2495963990811608450166076873800,167502281742206288506784034701499046985,20446937013938065559826819439795274,20447085565533853985814391834418251,20446778557613037031151632351894604,35418919665189675899982,304684285785520993182587984,2525695109101831875172808465489,25962128096456822802554303413787730,2466273990020272877568820812883,24339485793635942417332294083845207,20445897040322981142297881524444248,167492788554308934047472475207645666393,479980741257070119450057818,478771815437464287442246749,484816444535537433315777630,489652147813995950014602335,475145037978620399918128224,20445897045159274788624350966848609,167492788395852609019069918400968006754,167492788593944774493618177033409829987,20445897045161045928371370997324900,167492788257182770814102483078823943269,167492788554325856942911730565140225126,167492788554288380242503677062066510951,167493032161148778054734649825089264745,167492788653391292824764549868964748394,1101573250310191770843636086611219116149435956249238637,7601932224349245494195280015180157971411260973108375067758,9024088066540957122388185055422322135244959101064486100080,167492788435471524798960991387158453362,167492788395832055214065073866183842935,170161630595616440667853368485950299257,304676167236186241732942970,4314012766937239268501242878538713217821366736490332851523091788897410,3990493406529623334537070742447121568860342214131104561401376883514502,50624679106737802374300637231773483749048262094880973961174151,1742394604503705611719720784614390651329681,2495977296375096620244014636182,14318461492496729358452071728674033417105349800,760353544321477105412453592960381207171765305483369644,5709551623295813058546935834961247533507157168,85080895838114635157125880259350731954,2080011867345974132076659447647800379874484,345601252969982401514468078578776095488900768452028556839986577892274272869561,5149929093304977885535176296553075372330775648649580724753848305884355,6228816235081540447538819833056067828845923306274163924369,104451569501646689335898208879375304378902261655039097322606184303344495376064864112649773345319034260,421300193136901368039577773794286961156313803371809887827620961713,24015492190628864552934718363147698,424370153554797177413574067,696970071039894946382862043457019874254260,3922098712063833585301593693622,10385851581423638838244436716854715,10304424798714567733427097402383809,64283799626461133540765567473938422460386387031492171687435716,2535592584787124932802517704133,3783433712218764044849366146502,295012731564574978445974983,40639208133845812092179427842514153217196564420209469242765369989457780173,5040556491922684325423984145753546039837105615,20771683422314246325074138247339474,2535592586705766480248910159315,93547345726047504924038639065646387847381680266715,2535602258554919147658795326941,309522645665364093011074526,167502282069021249952232759449701719520,2495988174936495488300636315105,443712966668640041375768034,33059411797997385588195,20771683422317494032956601596255718,2535605886513257752479928294887,3783299521305050683868794789358,24339891873029890508270741239012848,114024229377126235351110612479413438764709339005781553157938511385371344436351079278068924518056762879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 606025270249519809018816565761323399695652232318642874886794331808090687415309445585626015828774150371642915614101963542481229504970190727102756897471575930214165135319589608397236953702406037143808949632410867861356293362841624682396169955192396773056863668750308807928577195823958391222781545634233062797163477934342677781326403323181701862266479604468387345419629956437599975069248393595725617882331872097216819756846468729565794359319469966078431634619023069006126677618712926916730141291169255677524770401839535729243260426605029903471593958588349411650139932310043407847501304117939879352416074164441757060687442572677486499833322823451052162528802438511398553145398620525196926428033220619452188455090906300569561188276641925503041224726618643814281944414274404228600746542955718592307030839169738660355384163917414902949931348751073242025384933084694915855003513764086992477825427737736640367405761788282257525307233809678121582193684517290992260073993688737614987068070457221022386137574642236629288567952274785885102122754002687872121343000055869603516204213134225097677418412735020920795691112366450056322450098775339946497322532985883927145547741129198146747145951555661988998608289345824630431450011155600763452705735219199138163770506683081615299967787534933522791756664901247762925037385240615152827987432160904632009273974934595142071593918295273422333770542794181612749051552649008784500879178136465648822904085975388219585926986931517342108518768224319394888782171078890518030156890851964657300888860993630329487112992821030590221305570608318595376954864304275713642189208854008608456754209718473594966418895846673176767911285722370847560598299633838238539104117569433183770840625688102799192535580666813492256624757736020514784946552558271213366406406206826487880224236875039304848866942162236996429803353940217319779494704208605493561619382497232846550608250472403330084809650136462959526350327466838561379291501531030616111870651180112830081799692044670131465033432468966010774765386664279522262366446543587898703803119229879792499687425986955199686899541561538831788688762509789677722155665611334169520936112202536261556320010322420764791212518971856017447307165116635613939644445188495041223622719212725589750631857639447558309094912450055863024161305401974521505537767742536351015169148908175386231804132423606537289587669924904021730112119625420711800259681437090554479540095002416821642907665510312228466592273310257961434638893205707069491717715406400975061239179931289616098355274707961625108207820407184179465936360989276001095479425486459948390542367040978593250393701806025111851168872858040526307875028342234127326598904375343944823546499093685954032609352745151744373802151286256883921492472214201464002171734999230973392809444069788601837371413698714511906105022127967977657665655692233027424767601319872947332062073378500717281201447088749724639378019705064571263048442252405160759883647250190549064094117392836191054370941779835246071302665287789397229099343897290811321272759569818448319707287737890517792009043801439264013999961714376498836074858100145247604117926246716389807563235861760594390647738194736658998415098179859952366861042260053159200727645487554632083594005625837125872759843822885950386344917093198204854654994222813794674365858316585227061434078340450030338642605063841814941206237960440)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [27829566915850239897897329395284119013037371456575284112081303865865969161,19797771156020980372297468034063883,2495970040014850519852415065612,36749175161640532418062,2436561008569273250905637690896,3070215825937757376390993583634,24339961177118580614623372737945107,309520579431856258723257877,309521760167592153471819287,1372100924080574905050861841927903262318104,167502281742206290277761537770163412505,37192779834900304764445,36750202129710532730400,421299791328740709516333876449144061855745185339476923787384888866,302267762221753456221330979,309522645665364082808561188,3451287890565191023902351654216534633808659890589761300142853683322405,766339856142885630747531773915814777082091058108472870,287759176754973586400714279,276876482852898336198139432,301058836402119036642303529,284125610047548080298368554,280504588657459513487662635,170161873984467609499862448980952325676,766339856142885630747531932375771306498951308370681389,2337507670063300966395765464622,3486192698523052831414101712431,1257864355311836881521593851440,28272950401160371269102046208475781243021702846388096009272112849907260977,10385851542738602906428448911433266,10385237513598046985390305850465843,28272977364398248769450688128410012366961877796578126484764358666844282420,85080896313541645765783302704748043829,41210530464960220437513503869441187382,134469390901559318796606807941294247830887706664503,696966750890602179998405235261374360329784,4745417992961802966228820109518554738489120756320141412207475685105209,588061104027466789758089083147088388431419,696982702356718342301898281168583326473791,3070244840157428127490381028929,109625290238385477457649492281969434623558860054085,1361294976529536858080047013021757680983622,13381971624003563297959823989270695592199364171,23042352472675360932801957113503308,1372184677127858860570870590998885185756749,23204037341696174039784774274162255,10385237513598046967382504410750545,754321922737388743097562589242226784502813143832600161,886066064697384050342023271810111143273628839283596898,40641526692552807558771732460136974097396745094338812108180753392574176873,3070159005391055660314035789418,7601932203155642955659351661944892939123960223400471600748,479160777402877334834305760142925125787249,3783299521305122719464814517875,3179170272957608155324469255796,309522645683327904588471925,113277617143913048035723902577504445248979010199158,3451287890565558918622265379906823552658976916406174543271472590134915,1524632498217169290331974388503337180470918,18499657307960841639601579058699912,167501876331732558547396441089345724044,280504588423245939216588430,37192779834900304764561,36454819997761696734868,3451287890564259236679758382827349293767247025993009786370286183554719,11330150738882840634184333464632599794106539685,304684728399063642671586982,3451291182177496054870706774981835578944452363593534154529065520766638,28272950399514465149052962799302308750333179149442864619078701280092135106,309520579377813059704200951,206050785818193509776291195886045437756,1393956766192847482679684316559761602944859,3451287890565730489272961904870640951789510025805987406268992335028153,2535573241236033231804097732539,315254232103632378947381752377672279304447534331143342853504168307596116398226655150752616776746479274380354674008039,1043087760517719054522311507681901211388208974044479375466421224372724609686172042005821956086,513519474621963082316458309672313956120167613433592349718217212677464497264535015866951053402532821189481503805480959]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 121954769077883267909573826796405519753660895640125062137129032335799278808288762075734993733628576998961135907679941858854822262132053926667012918454971254587442890808655644581752110715498756938540103361140201310413313142926063576589825983900781605075521842078199231560751335716159167056934262105048210360667245620704529219326761112737961958290537239569025662324555224744299092591384000660657638523899266683781902397904363700322748483877369227797423880073640230718234091266937456975407217927090546401019668693413832807189063291427852792455115308477017784797369864594764133840737760486629312468218143738191554034350555922045431838167868660212763978290177665262623135865781388082797697638279047349355279984991217909035304882322022094387281673617642402245377707924328373279042452804231406019679350978395566208605564909479056883932808567706498166491932126892212830441112971309762949013304651504247179106649797856642441318185279581189977257576430502832233019452927673550940768319817357484891994643558184720586565150401245444131830687538144972245851034568026911010322404100825464205761969842132634380177430484279920044779616834781992143896922472708805995131221184041380791851419115182327923089427228062847379709675397320762245182361134137150252089627288438984977216306545708925341948040672640547901283298248023114575137294312860478691994104532017654076187489775893844807566265287821774506249889529893956471082594653967214504463022784744865574944919120192809010874171366801523422685044495690249332776649113887559344020347553606330101529551187222581780859238496809831590539970881923653144911137603302737178512226811199149339817388236895519179973424408641929805763150971555415854056988943193797266617179140275415041940834657081984071844475894015252215811076987308543797768002447902158843494466614078598861418961565197571233242114110687437082807447157929335966031587539520399342745184244602719598019104522270697200004666547079177035507926759966220837081615819496364217614572939653986459128707752175128693728883129052659794019509396967988611082404071406925035641985207000592637921379925482067566778892664472707529691984304335750219296817875164885265605477523207515957819823045083421174437791918001052259789592569715742610313924513218249200469253478727650443824865221364215518077807665912586734509365043904697045530189899417494505806748646154459665908435645955320216395855061954296767572564438011647531566492318820490007748997490611770343882272643223357781919657048803380370471260144799356487259413504718159481719530662725852584220545058036174185994552351176428786026074126880914704515271492007766711234740456797014588372292977502530289274700904872362095985324867412933728896428416665056928534195189980953770655108540616714802127690123167868019722612648803588833885573805442800409990143706489113750562074740544827638494535754490248059580730146853041806727433713592792895066024908375930022765321995688242015391584632947049745239960006326525069786227755379000362387944577427485483130267054814165471634879659613041823922674622014672082021128393325757954564011372544203779408922013)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [7356732916616654745192127782330455165732630757818952654960,3451287890565730489272961726453788333879713665822582085117859641336146,304683104238998596173570388,1306842482686674560739539740471879649370455,2535599838342042629388156313946,23041728536385499426359923345760623,23041728526713354999686539709653372,37193122181039752356298,3451287890565730561108690204525994349416145830419607246605425256079819,960894948707252038683357636227541907533369350080602593,2104892146697010529764280445224839350809669889929709002703699403643285521391854056,37193122181019888132585,20447115279722164697725622468616684,20771683422310704604191402884866543,15543218857897588977383576966853636607105454310462036084519030692883086953787027268095]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 354645081938470400394552542739661464405628085112189836279492306034355229644940520827110740320206717371484740621815142914242952608257877113943100580486026774833129965919107059143102512330279416324491833047771576034678697702946790257733235173114191858740690162543915292626221092672559030472617713766270203260766715424248684548977113222367381030321650383394280776303753762662272928891809252542434240903408371230855234573939785560237405565907621445345050753808738313481712552112774484295264852371540247719117844502523130125086612691383234696855055491460882569027397134258888652247912209036414104785680474240361695198610119193562956311353986588851743262887332428499803319845707227908493640800024449200506083659516065264587319885038764274180150139836434733019711298299636432909363110295049458653461849303587184216495013732767749505176752076056033619824844171191486166354334764575663797330468582767254451151950615980221296356899596941372677462638189326401426909255764289087294951071291965964795727306483025102016997548324903344158638765322179115673818323491098490700789457657304143065062567389290639340806224624337726845147387015479614303720432744407753050252179411142105342730388955451604523824845870392883462050653369563028930510212703088952620648424703675763376464517737222789024514883618020857544209329669266471681619542027864959236600804703966975445332499734095342075965524397963739202658193182384355628517235543072520185475444354461443815912789820992851932231904934573847897315464546495491414209213858197512468232865880783825735874392582851184864323610579454680078078347084802559585647187282896384317524614346373486941904999049783825444284960178402372374696585577965715986551980102994863836721043534746868343355291027913543267395366262908901906197957170979487322789487227909012637054369326848362774853375777210835358092654252863952558421824689347654932133825818676091308956936085787228761669949854942869971178410658500024431453904697752355067900898773006628955688682480842208483797225745297848675826077578899488860479506063706730134989534801193911981265940820825918077539420762587932225450178174753947107298794989357543982060621184226858258071638340043689550239414689229946743311368166519466479498625552392135159220436966018491422839932172091297632058954194566118970658269046523526821712431226863845612483188625136603347206457492941156221995528767213537633953251974116946810316662802702343220819265851386533793620933092292964748292933100253855207670850606113790175341582848748478850445778250551877721327462191387662633294870650056287202499852863316109235697167920875587434949220889898946369132143908532988790642599153379207554021722870396759071621938452414491373229046498445989947963561671919031453378338737785321273286560354089180517445852919390506848260068766346794773640264279237162772553468003437118397)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93547345720602986809914749514760282476951864484399,253907698650631608804507435111357588017,170161630575802152093314886564942062135,2387028900330870629520073466425,309521760077504773130822202,23041778044314926414897535674622549,51428197183694399331997878061155628740220211833799245518775054,301056327482821820817908495,37192851901291509457680,2476164203885642158507863909137,304676020401002128203981588,167502525269798623939302408969818350359,212686865177129276496447943445840831257,304684876135352531145859869,1393956765138023519500501265801823294071584,304686056799063852105736994,309522645683363088961086243,170161630595621284341440529058708202277,309522645683385090199986983,20284846164660239679069400882586408,2495970041639479207779320603433,2971186667128732985179490132778,2495944647112708629194474398507,2525695108216388159634749989676,2495988175674473489396840407853,170161630595621283013238926963459892014,3644650234838872560057064104752,304686056600870283860910898,167502931017028317376596509431558972216,11240887865734009048951108065857113624447689537,167502525487706300050218408561988215621,11240936875035801192355192802869458186710950733,2466271571725911845522662105935,167502200899823163720375942702526014288,1372184677128393700239704140219540026827602,304686056654939867936858964,2495905959125297728422959522646,1393966071924761661866233452585819874141051,28272950399503416125760887004730293249129230633366242735368045313269867433,766339856142885630747531773915814777082091058108474282,1897365583239667542961847194529990522963236358109018649068022516214535895397606315,1633522862446759255690951437633248946332588,28272977364398046504544254515648521176395212748616301231680206904872575942,1916637790426945470043674416816278488392648,15701096803775476037677194707947430111620277194,304686056600870267754783692,1043089252608911796745806917041895355380743163077672510334202579303401744308188418822124774395,82030447154296610934526085556458511499411935175574447300063161944853318141927687665622141616557827071]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 110952026991526634040825302976790454049076887961543956981217402447090157653812423715240118189447833657749868429715457921831245570418795746483246337878361773693131719531970335099536021930422036767397736178336688505614188162113963377498622436094140093585048886422934757388018996317825619863155502540073509904573579707121769153700633111196505514217417332771817192959076987564687847147876137541770182349256481684589540125307111497376732127476518197035051501416952150636153882554853683475910269254102028005861783131767638875057386555231437229799520294038110520617943534031576407953777918347447469212883521428914384997433024249204347033275477457034478283190562539014269635856948947096406091457934448884828139703867083345196717695178878486030211807364585346380346730189529527478674936626509876525717016793859439342745691854240522201423034529308844194680577019497827554591208949486606063671714798245177456105042035888030414076353970145149554005546507604691648709766104920569195295421055853554180526479278428071270586245405650790045886400644935103385383522991609811084588290540451314788522047421873018889232597299810081437054716904585651964455711974345007444409594128833595231742525183678609175427676259259220670798513527057855119421006793952912530986204045451851938756741607120568576942265460478055201551661104610907116127611668677224838934420795512231826884380006025982619384615378829935175797747413943094696318880973181289118759973943640492253792797042440206654638994339042027414964162046511490846280314014188354361860066000830313205218723585548981467391659222767844380652540089697528910713927799889747153577521514454531208866717781562891316603833699948921844122376405001565527820576790244190460367820287407038931050321654118353684612762190022789327457739206463305220542689902600329467030172612889116036137783760480907505017488015371408357133468625507252762931576908973596416917254400820953465061910684756740942600528928627763867781026289823346341848480643075615391241622543861843005967661310177321015696397205721663274069405978719429006207822163639971862866275864343043036513314876368059617479292493050476624571840464713605335581638928855436827739656312153413403817817189635370774689867103592986563176183346176162628741969077719858273816604081582110944686516878876983754608632426741337749407905162982080195568123090388872047682521016572724471074735457848822378885271123784353297965616875939888855823000093697434807315347826701027895451210257046615744892217087344905457744571093329228913570471385013675793370576350400901509514881359677389966153185511707507239083822348641893260654996891174480321186682517998804002694060895766738840212789276369765559169383296299537812419346793595581067304794717951029524624280884244544866555024826856603506208276516544774345526818953478895909588945933990382782772783562546064198332966654692465920567485080397823721264825293992102392423481145157771605616651059519689002713787313154667212028137832)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3451287890564381851289170776911942786144035750820442306988787800908826,167492951031510365809524456634457728027,2495988176117285445546696123420,2193796950521390823666115840154087984053284412122526839697627318119388049602028590,421299791328659893956197604597526871249345632823482359730150483123,43204778195978277726919076989583008950,170161630595623702635801627092208985271,93547479541413049491555918866583086136698769122492,3451292827682053379069904283079450163422186882181293633498347784152260,26861594252739836355781,170161630595623702635963725889515955425,162183016831184294040464430752825353442,766339855786280625837692011125054718516069872054052081,167502931135893537380330440992701162748,77102552686438244295300436548065813295445477991856,3451287890565583462495796907783413213389789101573804117621187330090420,7871651419444433242553367218730107733549452317973021402556,13203282623255930242783188037231662111939372539,167501875955363722295059216537216230909,15543233682001649871884229279488555064327174463162216846305344502155949816596040427007]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10718183743210681722205571113310768127189777680136605842074257827858651965811302488821945404349571732075387296383141136560847075608316225527242641057515423703678255961796069023791925106504853717563042630063920784385499090716556128636127188752677716596283832989192012403107693588190156877040390000671734132365388967997553306027238224303313020380240637089062770435581010012759638402943042073413798967890934363938289486244890261315370042769689424381063582985251521861079032327978035488350392922800990684597521332708417049899951071423295221733262695036594047882981368531240230956625190483962265019763772613137557014142706584944408206927934720951688053622393771482129843839501508245792377777736310123314667550727516518989537873551655419097659153880420098540038723820565048465577474581267312098858501018079427276220613951242956910461782773553521144219832259978014140622517455883605765576117315945946540840344634205701857567958551203117765492562974052880759661386609334957878256724059308409718628790838307486560394074157462124758939743131010941702613055514809237020608831282847716611372572011954300109120529837405501444302079264055332199604316553954745307976075718677180308186172211704369159883103228120826239973191637217721822596374796439793459709486102443056473367245273589293251680277810317181555262578099708505562313769204591456609028150115325386177819323195628444023528383450167956334223470972602832004983560972583808099452214420237385606997791843572731219869579471389382081021703672432061173097645405739075548697274154537845343934283471903809839781975569177833544622208680817571167488463570507371986093855473654621357303311416751890481747254470098138946900056535839373843746398093404375330905135014117936352707240199931802360072210460054067876338270989600400075015455703909498765156113708410503706750543287924276082312010804522704102339497145000775194963703297355941680648274628767362314428688300024732686326968039465872225121041840972613480084041986984208681208156688782702661677616223859408531673800813449917720081796019693867301122655285436411760486292148516741787526240960202963279813866329134211505048192183270991146565587140989091611613676798489685142991363379260790052444795762905379786601335441999966464810504955672326018465489068196205788285860907974800199716164916438182745629544551838534911815697640093746293906063627336232185430729990741413653527940871694887455057663068735028472076350633028519216203011598338980838606951814372783465232430627753476406505339252053580655276717603163973713583703365648107140927109789729818720735792380752658327050180814136430588114554513649702870499544250263165704203228905603626674961246803859136966731109059644185092035553710152757960637066423822073016521510753962624794935347442137292123536462239087999459788822586566303751513039099150117940362187472376036671526734682455961076454564517904429)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [24502240263407307255064125641107063,20447085565533853985774809415820920,5274020775876254605336801121707777,1393964077839349371992191763219822231299851,304682367125941543480731404,51428197183681245817261899934891765833523825307900756829841207,31141382964436661774138,304684876135376745637226301,73112083572673243645525642276173031230,309522645683349901532931903,17526121473371511968435389931464514,20771683422317346423045591966558021,20771683422317493870833612080686918,167492788593956870393398882556507727687,304686056600887877120698184,11419353725659463138877843704222976889560377166,170161874014254340297492651642994960208,20447006391779643098642154321225555,167502525319322273829686943008972187476,2495988169328000753744687277913,170161630595616439782301566556834932571,20447135133914589469495707865851741,24015403015424706445376279420249951,1393964077839329561325671182007060957898599,1372184012108668391173292496077370488137580,20771683422316608301010691681036144,1393956765137993804100312750860609145022322,3451287890565583471480378000240463663286378270202093269870203657693044,2495944647112708629190716303221,2535592584787016844212437559158,2495963990959236518526836418426,20447135133916656207470478535567228,26861594224124881774462,28272950399513259553156008744919977164241122684397017298581275182472538000,28272950399513258743899577714167957280234635593579632378565864236914747289,28272950399513259553069195912770289249481634945112082679190459985146324908,15543233682001649871900686333268431831441925354756055610600966428733178619839936112559,231612009686305762843462084417845003490977052355450680279528996051575664191421,3451287890565657049225273198932922589872308057457526355035509660493801,4697649649309018503854439247848717133780342161865772477083978938940399664123768669078863780653296235867711487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 194000940644510990285127379035394213181800996724670095145956286358131486032415974635267914687168411206426606511188149788611112676576383375766115917952860839098100482535265328985265291159339206939724773080103194268042299727048037245540772242531345023532472682585228940074494563354014143273437090743031218570477647063286136097540545327502017084758507416547019785605872715514870793896578437412542160176961517603159368344312962511809070254243005371157290277011203592744472021020259611086031776592402427103874563878224976189487155240485172743937187287903148222976181297746751889081337670568913001723868906631874841686282688450628741022599905451683760504718381457674099188989713693307178810881252545141434491136577370769647083805560357543934368904011443331372820146265087088574757209709953717897770381336489225643621482574641678638748387279426645456270782455137868897617592526367819855642786660040937957427294213847457949030645211474942139461828487608697514962905120943555415027157201209755785153176995316515665176996984574966320015339197662753725311446693226307756212188361158255511511562834371965433771301423096938066145668338859061983504897984371528248984602870635387561532929426079714841311811473481022461970587960656367809355717124315844326062227953569181064841370300190637079321309529495785121714544662880617294390483289797878583391335837465033562533087309613689805043980746853220050547900631685737635669851612327518694716381606168993020206432958991535044278492190854572978954704020687075859650574856689996133413397631404984417717752564606091752931260395358187263808062930491936011633101368215810691709542329607452584700461902481756237296866400174600162344606258183642976432071485904356214071044589416378193086144045370041019174352174340544685606392782890969198491850322961865764127376842254722707742638706643549186419305223385502114523673133436543375296417274241883975050220276563439959853076579844349893925025356503900880192515588233136895584377218506116954815234829556912349612370876269708975547024890809417686191318939851843165732821678352131048306510474151402588014576223474337750844960592691251130223390451845700169070026212218912508662559234183590705190966870328258937535628048946965458147573012681033458506511812669883258220776974341323652435742678251413671979813678453524757758194066075266779305100073070906610645812502094036109351266319111872186379835214744243988800025770962630172062636204886251335285912754461442058220964787406144018598229872624844281074516210706108756506311874280234044201634929342481214408460098975928712934605889522375557727670133888171781223610238261049723467260457414645622870293179088445221497567114940933339858761663832504378705166908336385670066273245887137551138387557838955256171926311815135529297935783209879377498886092423176709343755132794798096492393387427025342198825995008123281937618447243266053338128425594452197021691442060598448152794436065210363739729131648212005460562850318028047970883928831038735372)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428197183692208551418290722304462609556816540804581493221486,167497494786494425800171499262053754995,3451287890565583342760813321764285670627067401315677248142797670623427,421299791328806572453218637597118157697514837251418336576618277210,170161630595598306780973469203093760358,421299791328806572453218637597118157717335176064000181895926032831,421299791328806572453218637597118157697489441102217088399005624775,127330048883912431735974682029316123961654856471272371626978980582860604005689398634523135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 16028550727952138266130212409487887275109663311293500734286924602862185990930503323095415903686355419417771857809670203508211789255303010348105913736862058743916306669009619147352651807938406636119913040316122371694905931843723141757295453258540931035314523660066874894011394594879744066395622381055634575090052727950341133618244477967800244668147906686775574089727138982958318552932210603132118545007150980547040819893132675433898126157868257730379282089515068055409816800639039921159630050036905996122669070537517852542738555997962066395920661064461318349588114637325073473790160828715270364325034035035857189227197696398742301623164958378433382568426515571100975615834924722485909197942897983561919103653768074819943390496078746990589860563683545202417695909152983216704227777606576867452884817807114068590570236667614715774994770702990306645421540537887658872666179679794701378923471529808885896670565270466525849686726348220214039575984613367501941371069200864897635320799524190664095711473302584416703051830971879744136754588464439418883946619099976922949568653806385380241720006320730743152215322645870082910140008410498786800635482079978191305094733636894295435943909151661996729630899555491847152682953028674759096891855664827153013614003511970581996897694730393148842445210758556499355804178315089265872127375951762460632946727453738507339742263979609966183912785183751543628698504549989445433713700781512691296366287177747068297703647985719502606123491820494414366419810861088090635357705031933852102420119017916909448470728005773051281232519410841945276710458319243900653488737340213896060269484428992247497175101529666880245439555196253031201529715266475679280202882673932079151552493347211316050438627820776401224356322752909432594566258986026751112130692043900424099129440160975566731887462683078929055860758381924609213423693755440886915746308494823198036837717432682266515172238385202546941471510981580111483666273434164467647388991838955293194315685856224435503284908338949678615746781715902772952451544344711156829521670523972099714758366740432667816465291268857802034019651544488731599412999978927414991669734667052229212600669350353405655575348982112546193878856533488292910289146306319693782611108428117613272764560932936934512247026847956205430467061566035821244123927475201301065232584864276925188191753925062325251008507667232424071443113736230254047004253716730018796136505405412604426662322541444756566637102658054492580181599877346777188012053672687223970078681057891270692179731826920246742790148512918594671771552180955216895014377993559613395436014940706606881854231573929890561283487922472136417205163121633884084341730576391952816945634692283072969186839987121579206762960207291306797441868260277707726450360948302653950214709336902839831784)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [304680743055750565086505488,167500902310498520961525473463497435666,92082364671494876976240320940938712678578795751957,696973397761173752458366480077894745860630,1393966071437934307737558459946718817495575,5149859979301428817428172805507390249486873615635926063178463970929182,93547479541413714511182195147998560831149006793250,2495905958682413732270446619171,2495976087006663130874186869284,281713662087026933195385381,304675430285287372860303910,304686056654939843777276455,304686056654944241823787560,51428197183686361072992558095105478724391932312965330603256361,11419353725659949976130658613623805122581113386,167502525418376822147102688461461039659,37487819466748268161580,25679903520584933616173,20203696699860567391509100359100974,1372167393512941244866700444742311768271407,20771683422317346242908187834985008,20771683422317346242837819090807345,16677027686300771461682,20771713136505508516041544615602740,170161630595552363466802677675397786165,20771683422310704604255181004614198,167501551813190989379027933805214706233,11419353725658651822676984568742896687031822906,11240860640485955884446600177642837104783796798,304684285695426984366582335,304686056654906858428443201,170161630595545109026441274362291071554,167502931046758226003364724220884429379,3451287890564381851289170776955509562933753407706504233664570863823428,20771683422312918736089126274607685,20771683422317345378078520914750026,20446966774069984527470893437823599,605616389332565278702355002259092312772341293971926195219142060679,145067419324312153434816918805848347014477941975690,51428270752460557705242812242715473409686226547552987841997763,3525793483219680904740319931333,213351479175073726508293563716667059144,11419370057219557848982453012372804156659608521,23041718632864447039367595415972810,20447135155677616108438983033105358,51428197183674303461449902904971541896928109360424458856082383,886076301097042549555025457428631789987652491685309394,29856974740725743968921741038103507,22717140643576434645281518821977045,127330048883897956289256777372450909793118622854163546753131587575688519204737542540536811,1017791214406245908844059823295175359290639370769017837,754341653054094178088928796186271542063517061853522932,20771683422314837413586215855074302,188757596781159605397637204035657673727]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 46364051716742829609357183584661367906071432254767625598846179106188296570224808922806737317894124094342144831849852799952310074889870862612195422125091453616636198980475271262429597331930709736491339828096969822730828787989451781527731591860310362796442252118679095105218599255789575265238093318937964773014063987214603658200412339280515199592333905686524534799992938277437194597915561060558079335824350676963000231756407472391792058045238511937968606146755749865792303080402019307176504750979118981114993203213937087698472008166760352550022639112267720279060158772321658754717870694286962971350362311744028816644702427607902243223867766628012524556230505915520381036911792259251448369971291487147898452626240293588173611910754771390600525380378044421125677359179715678199564795543905175468057601797417688023597814196655570397379561732460353804568435408117203443191357362789111811085786822377275188493025868202528035676512872740378400992625452963370116628744726892205335148301009903873569390348290253934986080154684409107378861842810418707438229757141073172286534420290377321697470320570654794192424320360143798355739438001493224390361114559447137946652056814539155442251925914776530854649032417664241244133050236547261021076768973303011138360835360059617763582196545676394968032976187803857297780993996773294362658501417399595700370062843583727831812811603497812702368909306596009755417491730652549292702713019513124980150783937898833423455517324600682308818970842165662641321238764349432897157346535507845159504505000788308337015111797010419474494639935088470066122674889471576780221677952420926423489622916216061051626581691222734388363397448170487119645513046668454858095848426950266298762630948136392070189967335878886519571435119081460222768435774352574031087332881649987184935234612447231491153530599478467409384754305166073190310512898336787045611907022753581925025560269200354759520044162393994056560627967583368915554072012721906047663403645320281522119258224076926159521864014322090779196783954460635505663395546365582120968547686397452569133544363639847730379302281396210359407706903504483294136311867292065472170699532694872529206304601915722756187002683184212700513686078311540030351336907652999917067380200350144772194832841178583151402573655596917707214661027105673078202017356856660170238652143635687746602703531344481307968628727055314879561274199005100149405790371099108271104709908840075543240026982189980695812370012341718303829976406138236244884802751604120867011688018374275398946938518584247486160389219174158471218719306578739229321959022748850209912961741642963752619101406528286563525099876828165098282652379595826052917166739995534780387007850470339025825721461158313246866231918443784414149787048041263914494604309378406284388748523828625748788013669481553936089724260959327122312138234865349276368473181468700910551075285690690377091401793739613051929011379491050077736610807729197485274811415336055955702368773279946807308696459285418792471796528053317159736347862142136764515881762564360878728988)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [206050785818136690262823364704502656233,51428197183686361072992558095105478724384996211064238943153594,605605943450268725616433145623598609801307148069586100828185898437,15543241092695360844386855775440611690160373295337985700125764040919218120766058704335,8544987157372144552647742813156626841935104455123227094340291596378051451937392809054252231863807]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 13043161170025423757703744188988326125756409016295201429780082254516222195022971414852012207033115223885924804085964093694159016294831269664712721187617731906125998803251394767484420016613915024970694996276366833458782490490449187101695495942052754943439023796535440006675843312435051341422530913195409315524607613952149558240049436076560044841538543794711729771766699121378435015081469854185445003953221030132229562064101385386259675524372283694106268900037022497675981741957965135652498655130931799392365492297514726476699794685052716355037742473138566631309025759086444385413436130918247410770812270504792843717649707356668352380097750744741872744826061292080577948883489004958013105477201519818130212831979948555383738102173499897267256216227202640510319136646382083098636075268297561344326790323102289738224383567371311111470561255443036153422777919322979744454413777162817673188343329324256904518098541348775851345815287945379132200322775453958933318874534798136313284078913815138807434929568981770543472461510561171192554409041526677206467375937974432929438543467007314233906675340748108190508705139109192911492221070769054666047818401730697060316674974339758800155709374883092327665554916463479524057437759036923660854215547131151185008794485720947574301720738554942744516964101169892807907996582327982146773176961215768949059944571223741383510049619527759690416818975013482617811862151976604593193407197826032678642725689654876744897694190528377989243351733933467353071940169471389099598075906538927175856326158157077242622310751828714359043457949135908857765417957622629887031673122069169823869886042287258218276523818957838702444727550391346269517392253786371091355288078471863398102425524580668680292248083167656744470233217411804837714943652968195708808198147573806671533691175497994413315130319817261766655272030440603245285247680080647741838006546286162283037574740800259744241522591251993182762806987939071188635331713699460838248631999932949991145290907492824593981597193029485133671257966168990187600447137505293316993482352502463526874800860319380738645054437224784680807771217167436070791314258553893031533422823337700074516243391261113871931918522957347370858572746233648604077731785213979468836712396487082271871660810294648264818765837347669573928695393540412410218621643926572095247823760795543428742410345482746104143109746117094569192660621313035651207385269006995527962716621260203818511272767347319303666868857288778301925368793175450503362163846296207662116510061435253371824452043982587019643095191605874469714337927426179738857895235021817574832693102998786265902259401391671001628852565840900715637515299669262397067025671244286845659849261568545079894862292852326899074783035319278061068182108932378537653281245705)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277856101524213998168036876843930508347777857794853482034,2535605886512176826988923203143,2535605886513041579697814515365,6277856101522742121759021350674784667392580193874057539380,28272977364398046994957795196420943227712528925987311646421822579516813123,28272977364398047387276653658088490967447096137699279053452825061447610195,1361292982524729259584380547932308210855772,3451291182177496072831465994574425124094357835603051982096660786229107,92082721298277856270632887147541362309099739033481,231612009672764895997838490764444300713459560669405168009345464955336267542428,3451287890565705942404082682081382972397771151164012801775553397829576,231612009672820847170255137027496582074800894209420738438314995317483313442812,6179405189967357935547245154514406556661317274039172083711]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 580803628423304403994765537232261055525503918221216711517529272850630079941346369669553107006741297582978875457334840506823962288500220921151849752819631057922518920276433700511830677543128599908481194350302682188112553352171390644032766583065910765483982908432798511465393121237246457980187982857986828552011989386012093966025510355085610680090089564159187788538517780063416628197245061545492889781479789165922983728960026612915562709541019642823222834599628746636508749824944792589802781293600387658503643552662877664812173749621563408386666710681984095032660064237457642671920522623595329987244594953913901286263451371961655441874324588699998517408516926859210031740785753202816153597100181681154048378112158625971233756987979800116900784084322889154542125651853924595650339029369866446884468659923136149160047527805982971883764762785444818012778318815117473563170168413819632618889582303929512756471949021072106281222150196085779283947444891990662431833415015912906397929651710988929355787233446260354789630592337169596228378818147813246589343896509677770961956363558273775791046905148089003476393078856054517382237213022709052397190092176927321116967983705274226140961163198774563218343239431309843956183041274984941992855912817948799864084306638492093441449171123333509905437612170349329240651593503537921485000597516059976864035955069418647844272477887496360637132234035162395072627543948781360388916419688554695705829598978252153647869201328720420936429090081262472208442972030588735300464823387884355258135430344903349075611510452346532508912633348685195168526163660599964280459997213332554774121826142804278426475846230262548459484923275593491497072937991259191700470762846777464973680002485879720381845971618279720780921447344940162085394181210973738429605654861835009158264731940827124962712871180231792535822218968564819706236883629600836706320180290271171823736689410834084909495351990982557193110213854721387165905102784272121850530418036104797224756745979937807832392464235266137682252839018755302456606987973785554702811070072301838031815991454655520344142712955941958138745313445225945934887097658497143082997907807753286161758418042278265686012923652787004685941720479047267995185134216750377416734735018355440473652994950523111225095448849024913161581631719730800946042620918623186568701417680263335344110977773925660014768732916444604653581310381743851841682071385761756255779821087639906838370569274176539838652905869946273672433438482144692629877977308990090402409263952852507723744380362037963453077577093052205917872131147957426142566774274684515428990427771125500346709806770596228299394675793687937457636313902844246188566202334002457164908965608899552237438608492585203952240523543201508521498565992287744136013670094508754399552953363618188389994010650903063988210323769651921005859021043133722670428648)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277856101522742121759021350674784667392580200474080096752,6277856101522742121759021350674784667392580202673103352319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 21518627875015342688077594203681423534773136159581626430285560853061576246168278919222866600165745744473930202279012441634062349599741603673890239544776021429842813250669232685602209983990167750056367372785418670816435613234282595699524910840126480020617618603058795843220041293093052902092436973854115827059567166716472122573579131419448921855860380746099529484227566293109813340757244017271474776476157029320039768364853688626182486227812302148505876016848611454014659553391195134770726655263671181543067918074780454073502840398731036730266646080083616229243922906002456540675562625782945321200726771355890691448365255495863929387300299183511646940387544604634548589014579943562190685158151597600364397465480905092396784573510477159580422452255882283605452791650499977337200689281727499398775151788462289915921377221505532940893565556325882607878204412718278705962936264348293285198802315476373034962644967975385301738199633288364762784040235324476637038567529462392465061382232170151328865534395530642450616790555408949070091615699940638101346626700511225802853356227563706425240444432771310830054155836647002127862438404071568017622212991197551186369674492670515094396325290769810355825807652658745347186336901213815931870014749211018868147388871686172266194726169641650716765102300330893910415178345121938959197559021603078904831164047148156930168684712352390157878682021995701269677970396348019011654695983304909498039504441243081055486541261600325266248058549630056891469033320988799521432524584405379433084683004469044001710148961551042648264101091076456184950284116777583373307936036279283695579097039674127327469951231267925489986787242171440415496792307914536132083728568250108522321851138441565021010334224653056286544968601761374078042859080042553463807074996402666012026934866343992141867754294219204676229767249434283484678682804173440846390007738187768982874641394545202032977383168316450230301191869058977888019663773882983166474749952152158925975200368240081312024318639316461519213181349149823445578205858871648277253528121380366345607617344319243012195009411704404382830469248599037725745404326930127634436759350185635960977198953923849132406396286543742987032196757636852891102593674342011164663801729699225673110495442637284879323651344252423646713109793029970128284707529726418368136501314705980012902552632556984873451765310292707946033729844437495333275620183871920753058595503359467895674238398109755960809141822375752813589749782526066564956260810687570673843721784471061925624220750100227694317014579059300032077125657035359770125131162178243260783060309789902610356223854064604856958972973639801831965173451145520418871401673936904836771320142195160663518810629375016174269923572563597177010013540942250805624844228757123378450064)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [766339856142912856660036785971043050218820824447496704]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 1 s17 12800 (Replay.Compact.unpack 1 12800 51137)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123933720511814990420773276030065330097413287467609513001237622192722271010816 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12800
  rw [show get s18 12800 = 123933720511814990420773276030065330097413287467609513001237622192722271010816 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (123933720511814990420773276030065330097413287467609513001237622192722271010816 : Nat).testBit i → i=29 ∨ i=41 ∨ i=58 ∨ i=65 ∨ i=124 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=249 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123933720511814990420773276030065330097413287467609513001237622192722271010816 : Nat) < 2^k := lt_of_lt_of_le (show (123933720511814990420773276030065330097413287467609513001237622192722271010816 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123933720511814990420773276030065330097413287467609513001237622192722271010816 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=58 ∨ i.val=65 ∨ i.val=124 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=249 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
