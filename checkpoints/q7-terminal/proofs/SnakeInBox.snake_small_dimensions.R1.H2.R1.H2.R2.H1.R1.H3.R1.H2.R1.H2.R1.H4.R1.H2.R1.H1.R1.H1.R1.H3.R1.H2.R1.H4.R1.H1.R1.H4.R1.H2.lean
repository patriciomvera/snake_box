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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 7379454317793767399558) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82209907429036952849055752))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))))) (.fork (.fork (.fork (leaf 116008477155459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 99516071190675) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 30238247673875))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)))) (.fork (.fork (leaf 1253401) (.fork (leaf 31338296188951) (leaf 48932092846103))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715094446217) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)))) (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 51131384569883) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 122608365592727) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671624773784) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 55528088969251) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 99517145063587))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 30239321546787))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 8486322021408760414342)) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 128104447402149) (leaf 128104984289445)) (.fork (leaf 8560118009301034123400) (leaf 1400875))))) (.fork (.fork (.fork (leaf 58827026571307) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 59926403915789))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304007577771) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (.fork (leaf 97318390243469) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015240155307) (.fork (leaf 105015240155303) (leaf 105015240155279))) (.fork (.fork (leaf 105015105904807) (leaf 131404458746027)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622121))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688745) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 97318524526761) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833297) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096)))) (.fork (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 133603213598867))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973740181) (.fork (leaf 103916265447589) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (leaf 9002857885867424645268) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953443865) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (leaf 136901614182553) (.fork (leaf 103916399583387) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221912093) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223)))) (.fork (.fork (leaf 9371810785588483047582) (.fork (leaf 35738222010417) (leaf 35738222010401))) (.fork (.fork (leaf 70922862567481) (leaf 35738221944865)) (.fork (leaf 70922862567473) (leaf 96716463925156082222497824))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 125908377247941) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 48933703852103)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 44535388921925) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62127843418185)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62127843385361))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 132506252353737) (leaf 123709085524113))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237843) (leaf 121510330785989))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 119311441748167))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (.fork (leaf 1794139) (leaf 51133398212635)) (.fork (leaf 122610379350219) (leaf 121510733439179)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 120410684874907) (leaf 1810525))) (.fork (.fork (leaf 51133398294557) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 139103322218715))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451415))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 8265145767599913156766) (leaf 1843297)))) (.fork (.fork (leaf 53332690018385) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025179345) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397715736690848) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076773038304034852) (leaf 128108474425509))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 130307766132901) (leaf 130307497435301)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808136231))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 57731273498665)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 57731139051561) (leaf 62129453998121)) (.fork (leaf 136904835916005) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048)))) (.fork (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 67627415068747))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900137643) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 59930162339885))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 8855504637150434525356) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 69826438324327))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192074449) (leaf 9445818464107210014928)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 136905775456473)) (.fork (leaf 136905775325369) (leaf 9445854497302812360920)))) (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827243696235))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827243696219) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 139105067049149) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))) (.fork (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 70927023743073))) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926084087873)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3211535)))) (.fork (.fork (leaf 3244303) (.fork (leaf 3457297) (leaf 3375385))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3277083))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391773) (.fork (leaf 3359007) (leaf 3440927))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3375401) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (.fork (leaf 3522857) (leaf 3195179))) (.fork (.fork (leaf 3326251) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3359023))))) (.fork (.fork (.fork (leaf 3440943) (.fork (leaf 3457327) (leaf 3359031))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3350935)))) (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3260741))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3375461))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3162479) (leaf 3211631))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3416479))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3473791) (leaf 3506559)))) (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1105931) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10604306462) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (leaf 1695751) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14228185172) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107044871))))) (.fork (.fork (.fork (leaf 16107233392) (.fork (leaf 17046757502) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 1695755))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 13892714512) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 139647641436176) (leaf 86871619387416)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 10603847710)))) (.fork (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 139648580960286) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276)))) (.fork (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 139649654702126) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966)))) (.fork (.fork (leaf 131953610063926) (.fork (leaf 139650191573046) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876)))) (.fork (.fork (leaf 139652204838996) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 139653278580836) (leaf 139654083887216))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 2 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 49 0 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,151736094461963,81369497767948,310099059052557,327691245096974,362875617185807,327692318838800,362878838411281,433247582588946,59379265671189,332092513292310,340888606314519,464033908625433,393666775060506,464035519238171,94567933251612,367281180872733,376077273894942,499222576205855,376077810765856,499224186818593,27651248162,55572729892,57720213541,62015180838,53959954471,57720410152,62015377449,62015639594,57718050859,62013018156,178140481753134,230917039886383,160547220000816,195734815412273,178140479787058,230921334984755,459649822396468,512426380529718,512428528144439,459649820430392,512430675628089,477242006474810,512426378563643,24430153788,398961164933269543421546558,55572860991,58794086464,63089053761,55033827394,58794152003,63089119300,63089512517,63086891078,34536232497912903700552,178141555494985,486040249208906,521224621297739,486039175204940,521223547293773,521227842523214,521223545458767,21745864785,25503961171,29798928469,21206896727,56109797465,59867893851,64162861149,55570829407,32174977212080062009440,208931102888033,195736424386658,208930563919971,477245766996068,490440443531365,543217001664614,204533591281767,490441517404264,486042933760105,486042931925098,481642737930347,34536448719079703908460,244119770468461,244119231500398,512434434576495,525629111111792,525628574109809,543222907768946,244120844341363,239722258862196,270509660278901,244120305373302,525630184984695,521231601340536,521231599505529,516831405510778,552017925083259,31947657340,33021399165,31410196606,31409672319,33021464704,31947067521,31946543234,31945494659,33020809348,33020285061,33019236486,26577834119,26576785544,66311590025,67385331850,65773605003,67385397389,66311000206,66310475919,66309427344,67384742033,67384217746,67383169171,60941766804,56645750933,302267762492004626020765846,257312835670167,556419732115608,547622564827289,547622564303002,547622563254427,556418657849500,556418657325213,556418656276638,538822176313503,538822175264928,538817880297633,279307900653730,279307900129443,279307899080868,261711418069157,261707123101862,560817778692263,547623101763752,547623101239465,560817240772779,279308974526636,279308974002349,560818852565166,556420268658863,556420268134576,556420267086001,560818315169970,560818314645683,560818313597108,552017925607605,552013630640310,25962752060549764190518612958613688,25962752060549764190503218990452922,33945864616760112255165,35421892403824187412672,196734912055399041382967610202922291394,2525699939344351588941450088644,218841106616742743149580487,25962752079892577304352679485509833,309522645737434884140306634,295005647204103767823323341,25962752021863695240977312612389075,311907879299243541086212309,23909610725211147210966,2416152792,4026765530,6174249179,10469216476,36780085470,38390698208,40538181858,3490025700,4026896614,7248122088,11543089386,37853958380,38390829294,41612054768,45907022066,120959970414835,120959969890548,411265941475573,398071264547062,398071264022775,411265404080376,411265403556089,391704363136410020340699386,391706724319651455163306235,33650680691584670011644,31289353326164871090429,394124871286943072905269502,33945864629959086248191,191337842970880,200133935993089,186939257491714,481643276636419,468448598135044,472846644646149,481642737668358,226526510551303,235322603573512,222127925072137,508035851194634,25962752060549764190503219527389454,2525699939344351588937154498831,26714110299565811962129,37635807919851809476883,305892768649057683332469013,257527913381994995692802327,276870726549865660946780443,170161711725241560927946590407418909037,110876397934,114094936431,29856974723800339790458176694391152,461828554846805744978694514,473913975381508598435877235,2476177510334555939557612818804,494455678061052546466845046,23041778044314926414897535674814840,116243075450,1383073708244919693518825412262765475238269,301056917940763964056211839,3793203039553154290014651683200,36750364204313750999426,20771653705709708026163038458679683,461828554846805749273661829,19797493857452180194914308276294023,31288614639056880046473,291386101679666085457367435,110874038668,309521760167592166357209485,113021522318,83493360015,110337495440,478750269027835068952154513,37783490022612003590548,27747218134252147839382,37783417958417406103960,470287788290532664729211292,105505984927,20771653705709708188292620749050274,36750364151517326021027,67797605706495997883648211980384342439,3070244840157428127491185906088,4549880197891332220594522149683449109445480874,170161387176959206638004697094633230764,2416744297419774144189433156013,309522645683402684265075118,20771653687573164220604610439745968,24015492190628864552925920927945137,105505788338,309521760077451992008266165,170161387157184808187556202357419348410,111948763579,301056475002715806500065725,170161387176991852063163601292348789185,37783526058004213338563,3783299521305122734857978089931,20771653668229170118764887961440716,284130628156466261864092109,159526589476767630189809071028414845390,19473460629488236107154419025318351,102820712913,2941500292524776632087035253204,24015492156778941603716304036172245,116242289110,99062419928,309522645665377284733538777,2535609513438380752900200042971,309522645665335495506235871,114094805474,20771713137710892578834817741558247,302266581756288516842918376,37487819638276377055722,25962752060549764298607202233389548,29856974740725743986936144111047150,696982703330798953933988280747377105998323,37783526084399740719604,25962752079892577412450068074893813,99062551030,86177976823,3080073407070967122474071757304,30550546517581829673465,2050233034920795848607724900858,70456386216624323759461067773664432638,111946928639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1063083234224472532455261551108225701363023357536257531027552351507997354386639593305860590160824171427014281446556822708355498532645626857431437722579762583765978854960471894702427476891713965625880461925486991647309126589272686846262180063457137114453603425765442038452834226240211943939820155033348331451194729364855955490812902841861673580726380906691708950623284026846655048825870509369100898406709937680373237593958923285520329225630891081360023304571124741594418650931282633493809682714583070190560948778965921583064740225529083493754381292449062452886631289181918833248450262203374881041027905602798861337756832596223628816115943005397271648784026219392134037760112885382747027908447852583057419877659063555598196189456854811417361490458684511148529485582432491781574014573242321668402735894968813582182286657264968936564672009201550690115815936050195857754639269131291419271454803103203966849550323004996392199259170703859599100054420274319220165123913615280324300101996875657327176404166333015790632208257614829298676831796917292147490857304996942839208971130608121530756652242976699559803975594043786951989025945595750214939286749782729068445676839297448026403806517924360742217354030159822915455726622898612399199111745470886589875249323256853277061798915163499595372124524054081500305811405822919837229852283438453715848589486163008890482313574746995077297065292417058825880751686219855942064717996556100866488936024612180650986873205063692509080658679188992490177148658321027224520282671117077075134880350649039799944689957763626836188792489422295243121790168900715756152726480792975159375217412995246655536789837531903718961829376748432005110229152068996889937776444448985017445329413294934666360843206138077113107673047790211489404633124463745814297563980810447179276234958866877022464898529639874197710172225637399629576047955216637928165856369990373631821333202784293136157322919197662850824339042325816321326348685639162209082843561917747498393472068707984940425516326428511513217006539977164605120162824413914608028562500683933938047452298602941361131903208166811980647407983770618200240346656669235762952074593391150944015304817557072801472029341317632654070456972859717913632568575415682194995792211382015973221040945115381170384828052120526746134302205741226219041890195060886044937809060046331740469631568508621526591767333164925823284983832165601100150241780116475629497163761559036793633855360325110015212311054165403237180696223218983910385552867726872807210985358260545297473543482162371055686479265863665851044178682396537539946309409846335134859577547351726827583624040937171969321232861454846886869463994161769380413685365114931054672863975921752039127462611695668668851095771871339163998255691550027534627315134061975166549011323251139214580417377296978074025039202524060387421896612651704694823509571615403380021315206419787615354928225061533531796701651664975202450104590152331549626587729677498891302850265010143666885006986510477393107896498228273438674863021615194353097440086067055327309811720942729931100600579884108244647068622553237216446187467324038758222024249169286602130171411993953961096001925659961974947151438113850606601056027909733360374091433545575466612455925379502438331798858175869733009188468780698891084998983737335464082190941930289154595455305845502457771933466573027007280416076578924011368298038955698946437237979459437465128740338972637347620457952279474263779300051885524251766236624046469054728757254729058158145128132048859318339346097157908608465427384358650599852353693243757188697536673675405013604042539527798331314569948063139416068538029190511241027172906638272531296263897919349326520429883596033714557772573520249331210285167624925738389887135246325287360452058231152011330260903554372083844371916994677851960851803043273912709744898153436627186052262689422097559760056346038109461979607694029812523340794119860422549086951824744810895014617608914284655951206049290779760556058557682613753168204112491388332024392122305132593567538573898672559744034459281967561369086174171520206957683120613097474)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [86177124864,115170382337,94768239106,20771653682736427095553918586753542,37783526090996810486279,461828554846790351815905801,479948568225676996370371083,479958604479581744309408270,70457359891139638563532955323616924177,110873776658,2535607095438771179502602064403,115168023060,29856974723800339231959038557590041,4612246824929923611,309522350517465511801360924,24015403004544226530929624579445278,22716853402797709424417319644860963,3783299521304960605267365433894,25151445798269497118827035401425452,2416735828444972180940004954669,114097164846,2535602259293131190784249074297,30551086949543556977274,51428221703621957729019417414622445831758174951236872143016606,195868859424670205243167391,227305210955793596409877155,276871759909884336914338469,2535607094258431762575966769831,309522350535497500080345768,309522055369566930322854569,22717170333583424735482398665904810,309522350517430323134304941,3783299521305122734856098255535,3783299521305122776637540635314,3783299521305122741453168022195,19797682029174297879332137772880567,24015403004544226548948421135438520,3367345621852282965716307153593,102821302970,3783299521305122770042350047942,218839483087098071665021641,22717170333585490824875045145940682,22717170344465971189690463112794827,25962752096817538850997489246409421,111947453134,3179160593728676871368181158608,113021063889,86177518290,374776154674522877107835604,3070166259093691429063660081877,127895220370994013727906730510039206600894300590808,2476177510334501825987165655780,2535607095438464763199831970541,114094019346,113020539667,86176994068,110873252629,309522350517390715477791551,51428221703608438169846302765526174870203230123655107636532044,3793203032468739777818263032653,4327492740069873647369543302378905913462139018772078180503325330281456,2505891692593889010110367044596,302259497341767517918794741,305885979634678630484775927,30551086949543556977656,1393964741560762749293404449871119160710139,3451289536069306986393720782435419290468290678852302394510207152460799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 62470970991715541046766244571832022254816348277624682510582900108785922134713216425250951358035459404698076389357213459829570688600487168691034820308375333068931374096390796124602910841783124906011293381834533499623285309274354064506134532225509350076989375683220043010586834032763972011637946890912923796448713477600260506516403728431379957747191518559863312363840435368985844225689232620411913474048079313971400575880972124822441599858109878371803019938980311100612320847656512811673096277353629308109314649256944763816964339170220478128760575290561043899631430504742360705908786551788384858809910431921499803562614628392392598768684236808777032268396573253529907661020976027329917919780621387738635108014880824378277828121118831182407560170625337499379228851076523007966502839328946489313472770014207936280478424276694135105928409134369157196298903344276664736146984178522869489239844487573871523043625311375777104712049776994975340571001584998295690274266805336713517572386995606930466201207249388727418614711353742170054708334894438042685678034963050987609845502579934391604406273680599408019150497373929120792580626499511529667833210274567508559431511533290033724223559165711784047594897809845385490521301236804003079296898187136569507666231208447776505172986576008898543524433107178388847004267104071574645911922699451925848519387629033193079912181797142051290495649292627725146898792135212411000932530298615555826554493669155217825377208498544717471965229619221544609883758464105635529501342430746091851269159289507040354673168713074877105766812001011696237866237030196437150492848662905522011620049800394789212659371334596200632926614653307214548950291917972350001042093817948902133452607547044597891654864188288680117167181538179857640102103545305113984438537497481256098946116482662192286003571305712472781041365416017104548158100578911138967050888456523033695521892617267130396329370999624248455015526580597248149199782536917940509387349408854625497631840512177637470100118514933504468810295790631784206892436296211365868967032002172739767108109400036053507713214432504675541693649363855234577189212665959449146329925234845899248147990871355203801800470048992153045649765506185860043670614903421639378856864911975095486232144433161150102356080752208422433475368264156133508638956394027627255685547718992689436415776437223346561864434013794883562736044296380579999402499651172269248878968522606147572067615691065172299920335089097784180596491560719690733743156672617559140655991847566295668282744993016944555475985153827193947613254448648074682149352825276158805575431908484894974639526549258685768032034496259770699066623820248715069653050852127370590039663352465133352335959293978923004650086950022420874241497036034420422957620798963074535796790368501919425836394144785566303330629434691067501895989930989948835852597929525882452142603394705777891638537558191890293174394529256484528037942121804927409869927083315506715167158689546081626159368771845580768724016078491687112688540635381370744546073733860886067317692364339191481805)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [305892030166741407243736123,461828554846790343225611324,309522350535497504375313469,37339633152170875229247,696967412583903376551116235834102146798660,20771693325831903340027461757736046,24015403004543193405155310282773691,766340221518403857818847018141761591195630437149873343,162184314905398927747515689559831188720,766340221518403860477303009711595404677908669729248662,16794845414869311612791457243764123,37782661243688307365281,35450820526652404919251298733087997236434566146629221749207906488261842371,15543226269498686830941256201495333963279308107736370149387678459445192921667693614591]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10362147711670189924087035445772253422601441673178001512643418683328072613142374906216525807831687045523320568170951196260020866300528181943550276898464743320304216981723771403871495312453940857047858300980371177280604324914116978264514523538027346028616698679804821992181659608952737209347093524173286636878739868515058028345632783918794247707281349581716595099717279226001239234594078968878865701165066001656182003780946481194157373429190439101118788747597995706938044071965145427672683918662144437554417718152519991725281555007315642175055601459395052608710609831606600117626893706969336937032505480150542250974947732249831593417922650513256528922825103283305823723012127843551191486216332675153311258680342024832101837442922238913777565594575405603906134822029053219232715966809860203753186954259959643497609743634847809986312740152956926429284720189615181279845172120498098992168095415950745291602181695951113086732949749388942693993016868728700888035310706401118216607149746857169346538606158688848281937413855761614660930709351645204364853766329199221760391470629837508881221246347049986651792838819399378601911365492970390352596109466354891288897986267454536560946554942953666500045432852049605104671471641452123966056664767493780857885476527888644573186141880682285276873938489470408004385434521779276118392277993737392927205101659722709952818695831913038197089178137519593569300200860900213318020041176817838579169794907697334769469251243182983562877070089199121938121846219581329823553891816446107053400477619684320624859001511759522467516769418480368218482991568475157740027774612898633040360540484564448628405725702960498589572451597721047992361339774438656380623073841381460372935278872105301036401084929851604944212845571123568432594054156979112613529303780342772750705191940019462309306674890065017757828735456264497520531669961856298238576727756880556032941864994942394278920767994472835949938123634433720681497077160364966848875094164507128720966103651042102473171451619538202365640226591247950656784677093674886550940991653704957413264809917166072101814863861143078645594705491796088528206717800174139299059040645899403807119454635780375614409935824217613887866327997454671280643875275627079782740371174216882568728955331030793544230587831784238087751325450814089957703141570740800964008375106803304791831904479872021934136226671822162186161862024243312464600389566162569228506726935269340818375495460265537338125324803290064695516203825167127585760633615717610774633181652887326028017268241508489782248099109617089712603924628951662964168545536379981781970146490949084945887337131301812301942576049179859194402005625706360805195677556765004206345898888848253196955179777599875485236822223764920660448560347622509194938272231028014622263930728681291319530884553323920508605061533154)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3793181271361012626553895589446,93547390322070783749670777552684733520899581318983,23041728506159402222755220095014728,3080149569840360739476367480649,25962752021863695313052503131985738,2535607095586795566837647447883,85080896313544063617944993504364599117,309522350535497500080346958,305893801864919384413312848,51428221703618304599483071986266138345595346998598864439514963,111949289300,3783299521305122770042350180181,32470161148251430590295,99063207770,696973397761173752458366480077895551162204,25962752021863695096846731642181469,3783299521304906568672933287777,85080896283817780883480220993607145314,116241962851,114096772964,23909826915584906827622,302267467254038449236809576,33649779844097590302570,35420667275173707650924,26861378024972473800558,23909718829193849739120,37487062721259958671218,3367337156862788469287585191795,33059484033738884519797,23041728536384761322409794609125243,23909772878986988361596,32321614270791040505726,696970071039894946381681397786508253992831,102822352769,3793203037191682791817545258882,270826244341085788651362179,307094019379952799304161157,37486702611429177890695,470287197922664710911760265,23204007622672750039024606754150284,22717170333583424789525594193958797,85080896402675740690495679971961870223,374785156793719442012575635,51428221703616842919325441296341866616646573187580092383926164,468280382616925646485327670351186534471574,421300193161421302541758105499777412914845893830799883123678943128,421299992196059105826178565999735227906450797563762201545872938905,421299992196059116788779054028955073873041651108602637300756551578,6277859094680548528205415146936406917110399288601545185179,51428270755453715511649258636511705282680668300512017337194396,51428221703616842785564529571599655478862193664703482995578781,421299992196059111307032735225995278022596489800348404839156193182,421299992196011220456406734719880791012928081111674981543782029215,51428221703617939580891106954897292704374074968483786203764640,421299992196071086851761213293897667119185054711250002657925830561,421299992196026182943634533413608210897282667987088143914697136034,3451289536070263329461369619493751934061944310910558882530670010079139,421299992196050129647962200256593668900250544192650087569937930152,421299992195978284419500445279950234622941071608845645204549441449,421299992196071086852162583148004939077231840825903316880986118058,391706724409732243803740075,51428221703616842919439779495102949528476885218939459819444141,3644650234838908650420291540911,276870726712037031118575537,30108185147923100735410,32173968282603196323763,34535439789602838222772,31584104822205691008949,309522645737445879256586166,36750112020318482077623,31436639013189729228728,340930363831959589640279993,442485446296811935570007994,360275538129070279925766075,442483380261475680100227004,423142632894712303955417021,308303831273901293110204350,406213243949297436000262079,2773092083064675681564833224640,493257378863210619048630209,4209143638755366494641562392515,115168221124,113023031237,104433424326,105504937927,475123491568991181428037577,484794307758040261008234443,484794898125908214825686989,109799905230,51428221703618304465629600134245784357642312482088032840619983,51428221703618304465629600134245784357642312337972844764764112,51428221703618304465629600134245784357642312085771265632016337,51428221703618304465629600134245784357643345517770559084992466,51428221703618304465629600134245784357642310860739387207292883,51428221703618304465629600134245784357644526109391276496295892,51428221703618304465629600134245784357642311112993746119989205,51428221703618304465629600134245784357642310860767977731430358,421299992196041153836816263830095542882753997047177409033380206552,421299992196041150182794561560455879895843486636909849179325372377,421300193161421300348568854844292889769287393363407669795100727258,421299992196059114961188241961508807067505663807563643398480893916,421299992196041150182437684299741465457825166813952958287072630749,30255578934535570724830,34682797512225863112671,6277859094678095375448197831999626552905927068514689914850,32470161148247404025828,3451289536271204225611708914397160554562083487433079666078317389191144,421299992195915426329982047352758110908309959526943840598030718956,421299992195975291264147180701071856545342037527008564752361101297,2476144861072528324441068771315,51428221703618303841143397037463868625177834940746374413457396,231612120100742648157649837251363447811453666600787617109140943599445415041013,270825064199759061132023799,295011698492852656843921401,302267467019820483630143483,99064256508,2476164203885642158507327035389,2525627403795174711190430521343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 320229095264893093867507226496843801818507766318931767331265581720646708703836501559896653410112886781648987940696033207211952555567460890049926454731852617947055050502079905924190325993385878698689159538577111531287411588452121380938171722104773623458516821467639699388315152250726872549849475838181954878873905043036233258556817066924615752467498303169308776560739429522456031679921360143260376837202940793745716639931661370992631084431411686479961564037099139917154260093946066009573019387185606523326114003472099061066952281571754824829025461244462212065623961600894799526944443187266891093700006778331649110512653109766376698381901920155847484433407059317512033378617928723725947060136474226598251275791000618840332523560030309269795737951397882267890657726400587722789704237607124782519915665113078081546251456466786975957630572696195698416779463247982551782251670885612699642385368017049818603734398039886487189701831478328630758888814451000475579981986295060960007909374237316514622984505771164454567008822388100345553099363367859371508497317244513945040072557826787545436316263308044464436143607684709828302000041585348864229105005136981451737764395168739997079881937832414170309304480931028836852381570388634306185874030978002793364350223558644286333615423304788557574671355246206562780548591788338746225298988986004126082307040032605867603432403898682049083719396669831709753805108694481641056082447322293468727280060047101665221504995297607605108751914179697209061509334712905122453003271815792895846402924850761469475501623335200291414834409739688254523900877170538285974159339955286689553123637534215748040942479796416774953316253589823606046447556285941915980506381912965856936068703010575101897254716608310957692033041453679816591196729996834087831419091766115983955869458368721868023601294551040792057505883004005350328072579632071589351442649663256722758966193357321014649351911397517694191452987601421556205780307142540043945796485735531005019450756433886202952539961574741054901016801906652287421726351442523912334720137766007146384207071876149929151158155460143682747791600286310250646765512815175525181225577835798743062497903200823144128748793543457780830026677108142405154483165861009852738587101177447907144709102138197759180788958783259334800171416793863613456210641979299144908670483846355360343407743382012674029379175463007851769998943303958148752919603458128029301398255240783512300078212312385838514962573185273778540586131851409501297203023018959918492583837365952157221798961665601043611659885309787970843242729960217160761860472047020125529125165217887293048110482444092120225225375917373866493899458480919172572905513013167297162537290293829013145383255631335639001007176587707888153876763373373793665460726708504265884790318785948186138313460480521651754535550994307217216513497758296222740503969418715747500802399192000308400566628233070656235243061788678549164866747024945375137683432476170371754156099081530937581209292315209215855956894802499847493762943622879699688652667689461919935800981988907034431165937100331353879104689493411973966037757692843472250189073157434025727865540870949327641187287510617839350667495964655242460038290105793015145140157932024685399239769318547455841311856960559649967347844354954595743325773906628)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [421299992195915426329982047351428882912525043654040029139703863300,264782796933714012697237510,2812787166336308824630218070026,308303831273901288814614539,34978161647371867461644,51428221703616843276273480743075859854710033556188877080664078,411048357058066173695498256,166173297343346817027320409715485775889,166172485670591416561234960056685762580,2971262836539134610507591456790,421299992196011220456406751053434403217974327353656138268656179225,24339961177118137820708011818653723,29856974723800044570495395517995036,421299992196011220456540539191071974751777295421310871712817911837,210375526141816237342857246,51428221703619401305574001468216872912471872312321783934916640,37783490024808610928674,309522350535433726526887971,365107256982870868519884837,309522645611320897482627111,2535609513438380746312258525228,29856974723800044570495395249559597,36455018197933184129071,25962752096817538851017280992876593,4129898543899848922490707777586,309522645611320887280113715,309522645683378491520423990,28042438110221288937528,7356864646146765486852375785961847528991180199388343572541,461828554846816746537982015,29856964820279730287453196325001282,307098446706524521676904521,307090477604956506113710155,25962752021863400093087530717976652,34093618750726335109201,2080011867264755377696292891230525643757650,220049882736481432115583059,421299992196071090139069390734850125970216333036362356839962024024,461828407020607583086942299,25962752060549764298589608973473884,3451289536070214346486071234402145637401829793168031121137817164355681,421299992196071084293062841411238453155492718649607126164532271202,37634727000958949562472,309521760167550372834744426,25962742176372263129399068762052716,85080571794990405781694210867874371697,28272963879486392457391777019640372843302398872247677198416436048736196725,51428221703620862762571730348978685206325253715709990116694135,23204334450932379557535878146889849,696982703330798934589699265315005591984252,32617663014660034664573,374785156793719442013100159,3070240004454149668973682399360,67798741600669224645452894423341996162,26861305925593503570051,1383073708244919693518825412260563230988422,33059303711606328694922,25962752096817538851015077942565004,309522350535497504375314581,421299992220605985665816114359154985518782842803339533360149993624,309522350427382521722149020,766340221518322189385766336910389840571589304712599715,305885979526585640750291108,2535609513438380704522493204645,2416735833167915194939288623270,24015403015424706445376282373134503,270830670784978366701148328,3070244839271966386558696986793,421300193161421301445185775460087942421380619498530263206261069997,25962742176372263129407868882032815,3925285089813923651213192390553027865611999409,34979170576848733149362,2812866950717478447735753808051,37487819466748268157109,212694653870081251430629978591428778166,37488107906035924113593,302267762492004611255802044,170161387176995477069626962895728023748,3070166259093691409269766527173,36749301299813494134984,309521760131528181208062153,67797524626382444011397843746247809228,3367337155682124784364033808590,51428221703620862940999470008706610400272656105959695953336528,3070196483124643542324197759186,24015373314535170207209913720805588,34978125583382422362348,5709606068474520408701089974772320432886520053,281709381649664939238496507,51428246235525060051730311142312876975731199069159748187101436,3169263123504034417097611057406,2535602259293131190783443769599,2535609513438380711118757665024,34481304688683962324103680413309185,22717170333585490806856248589949186,24339961188000683932649102191532291,253907698650631610280138872415893887238,33797822254624552360200,276871759909884328860096777,25962752021863400093087526422354187,32616690140372225661197,5709682301696517132684382637595283649372756243,35422018535405181606165,51428221703617574026956029924290938739350902068311652746303767,51428221703602957315671636638767365249763554126036475279481114,51428221703619401082550215929298436450868445983339398659217691,31436639006588096059678,37783489989615380240671,37340461887071689808160,51428221703620862851856378911162203003702141013503031571814691,47815762257045511870756,766340221518550862459812855127811582508319193596598570,6277859094679032033972448623035071058337746186459490982187,309522645611327484350404908,3525793483957514632296224037165,2812711000024906160495431031086,2812711000024906160493820418351,24015492193048044501874462109604144,19797890003100454939208970683390257,10304553583165017636569135665092914,20284578701906152033814639065143603,9087618921352024811390322480585012,253907698650631607918955630976775788853,166173297363152648434486575964558793015,57163132643667681455728475384666265912,70456386216586847059251190246918003001,2080039781052617337283866620197561972005178,15612209517943605191394862202922440310777485627,128617809089700860333219428829049656055407378110784,305892915610443749014706497,309522350517454505409943875,37045548195469024041285,37339633152170874706248,93547390322060814377443113854424591576369468447050,19797493857452180447151076344535374,51428221703619401082550215929298436450868447604681444000962896,29856974723800044516414816594991443,93547390322060814134004679796416323533972993644884,309522350283243140362934613,766340221518322191380013988695449502459938702489459034,2535607094701207700931704887644,2535607095586705494857716996445,28272963881133705089731988155679665477937816807330849468484262812594379111,305886274782577214113618280,691534862065506381993547226121776928299371,309521759915375181981063532,461847149182795861154797934,28272963879481168903317106704016064980634164510291363816896119848557255023,696982698705854903083654755735878830332272,3070244840157428127491186432369,35420847241015636302194,421300193161421302541758121833331025119892140072781039848553093491,51428221703620860933763616769640100918699750009160939021965684,430393531643407235837729142,2476177510334213595615309437303,34536502762275232356728,2416740668871193653455987448185,2535607095586795531661597350266,421299992196041151278965325711492205327136434280072893536129685884,10385851611655196043942966307625341,3783299521305050719057461844351,960849276335010646989219394831348487276977704111643013,37783489987422799665544,285340734711847580704872841,231612120100752525202633129246542005162318085260527390719688013191891418782092,309522350535486500937537934,309522645737445878182713744,305885389230764286928853394,295005647258153567937763731,309522645737434879845341588,51428221703619400591792260773509969368727445261770046976203158,32322569069099636365719,290169058301530614695238041,3179155757435102593695609919899,307100807313368986607196572,23319422911065019685278,20203696714369596246749858442811809,20771653705707346338470061759666595,23041411559657060924858603296430500,309522645665377289028508069,309521760077484977357625766,421299992196041153836950117301947563236741950082756769377038539176,25962752060549764262578407898847657,3496097430124663032834954893738,3793203037191682791815397775787,25151445730569651220407800007072172,305885831898583260891945389,51428221709610096249291873343763804081285258254097754381785519,274510732585297806310147881850239228336,276871759909884336914471348,2416716485631804297076852038070,85075865751010491087161078162454321628,6277862089297492578646822227251504417897696403681767168477,421299992220605985665816125248855746644813814173666542142838708714,231612341010571975901935956001362125286065434393259188548114843176638739749375]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 347984268004931026491352031348118829210622434929134439219244136841858378372476042285435987702029605266315990127177718449163503298635650906308831852596486529125423508558907272532555492411107537053599742292460832652054115670533934516328211289183771733526106933906328967171845248553155732814400769470654687832798928749740151586478756951954726453153706533326006377951885883858194210343843520948311003895580666626139671354714673568095322036232843973141750654641455872984517931060537189195208223427109224104809008056106056993399954652676402441487111690189822975841166747978526750727786133865581292026852674986730227750572523382658354923842992131926327161099900595137739285494881522640386231446730138185598424415178204453312362830553133815098924154594483223159355210903594873071138190298003618013289971335581072799995135367965396192662221373553440808228412223361507480559348381590149666616427986397017685066879029826234113151673826909585868650732098448652124578383182087473195112101755152567797920074820168947770598056890942416499467704729813517141568824140268067081693315479537086448290316157764643299246228513692665193163083956154856438040354748163156086978053497650902977749856923929490511824103989438865775209322478184508341817857642462618132069389016395217848862859804528002581122972652815676543892622524105698372625739738505612958607206566781891908634530261516683312106436286686929316470830526391922645462570103588219428424407122324757129538273170582037135380661761125043265571121522524145683858017884340930194727048059587108940068480650457099716859017261287849346019745185573841328248570657579075338103075734833297476021052701705228936745655646647033060578656726864939475339214621388553168646550886932868852206314504949076191536654067097778220469491036314132037714116253864301258537501070304986024142790201458655754214435022484302684748429118527550449375839769107676039552468473794291143312979871800822763548132167138982661315674367837448458975704434585769913755790634831027098311740532154576242939491324029425333141957417507329585955459880923298169318266427025328875503924900728235699156727923951701962938115877175279897926775608421817963475098003176110879114819355863491732269255212439708931973871820683005466120094451373532283298013069604881529131119431103343846969224959396466940302672623438586140663930084340778169107131604539581408005034714019294607121919768034870440954793286696148237790772625431973300711038068774973804571527083607294326562507969493341655258286743920164627843774659133347307972333656163084663576466658515072925332061061770065768213115847225382548604794519952143276118436109057498286056949790953466254253615994547440426896173734589019064676614006400647153985361128155069336108753618327060872111782114893888994707543129759143226194951992168121475069925237388748771053950670743186310965343235091492946879289184449138124313421448768682755236380802160324599122571478931671275603026851000302705646519749567466581248644833595109009961153867105599283714725557047985498089115163549085120715729301357696529477743639330810414368153036959399317094018876555109166713442224744985194466060899605100797555317173264576469084858092599445245155151601844817617438041351751098762301909278191451310101408316497446817865173093805613731056539551751690279379540650746013644635521892835449173329742779811748981229266511256017782803358080489808065911187542460676263183610043621557894772016947540138837423305957582018100883863182135019666036037894078470729354116966052364083866733136280931815566346626882063240217566669254944598865943683950736978908721919044505719463860856406730563848661526733712009486583492850825908098861817725819099373038274076402672749638509996808571883831992413859331210859695259684282121151317672)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309521760077504764539869704,309521760167611957567560202,309522350535444721643166219,309522350535468915193944589,309522645665370679878851086,748378000083626319586686083944394951626092234761181714,6277859094680280875703566337930997058561014494703825885788,51428221703621958531868022633045549793849050917370620543933023,308304273995745833367509643,421299992196062109212667658311324552399052942961301243223855766157,85075865770817532749033080858889460367,3654553748068777178231320091280,461828554846766162560096914,1747775317402283200554601264791981019765402,23285474029140240649479316111661731,2466271563903627561574280108709,3070244840157428127488770415271,29856974723799454220641849069542062,3644650234838854613822638234288,45749042318667342387890,2822581878899608025295053920947,309522350517454505409944246,34683914569881133914808,23042352466630731744595246041569977,3783299521305122741461758974651,628654258271068289620213740985343861147948686766181333073199635134,295010370147117773816502976,270822702007711306288634561,421300193161421300348702708316144910123275346398987030138759060163,98525616836,22717170368644487329777069427563205,270826243782573464965388998,231612120100673533551253785292264657265416976364531707379101612578484735056583,671417287608755668156543098120037286125123320573853865334723746504,651671232920901195650683467929349080065330490186250906974540438217,659898755707507225861458313842135832590244169514418806291283483338,640152701019652753355598683651447626530451339126815847931100175051,646734719248937577524218560381677028550382282589350167384494611148,673062792166076874198698067302594636224002479694620904162402114253,653316737478222401692838437111906430164209649307017945802218805966,231612120100673533551253785292264835693156636416975454984930495424165969009359,28272963879476749701080784337434563427491515157069970222233214615344519888,28272963879476749701080784337434705006891174972100548713876205332467718865,231612120100673533551253785292264835758498827045195521693300484679265576753875,1307904426916332338367276582358516969768742365522945255109338486866765489663020917558557743829,170161711725190781468621978965110364887,28272963879476749701080784337434563427490947150548939575828259331392183001,166171430985292026674336877205701434074,1897366487864717586851871009114241207818631791968113499604532259994180090975165148,56377825827973983312605,28272963879485186248427753448909396270882806945942550107298730412480142055,28558900526089675608296524681812720,5709682301696517112872505862614483629014391540,302259202175828145889712885,33059159596418252839673,1897366487864717586851871009114241207907949110296626475983424791400521259710356219,1257883702847407272653900192508,85080896283817785163665322033730820861,1897366487864717586851871009114241208353915013606402323675400430910018315207514878,411052931922660649335397119,3070215825937757376390993779457,365111831775401148487539459,31879288760580645821189,309522350283159571036281609,257528946742000473761553163,290176585582277488735951628,696973397598874853084086703286658026478351,29856974723800044570495393638947600,309521760167576760308505361,22716853391917377047885653850888986,22717170333583424789534391629159195,696967412583883564673603673563082477542172,3525793483219698919139366247199,307089591692866605198646048,30992789678531565876379096182627105,2822658041669001642295201635106,309521760167611957566511907,256317953139404413196344100,2416720116099134412839306042149,309522349724713217242340134,309522350373231563583691559,309522350157058781469907752,309522350265145172526799657,309522350517430324744297259,37339525052583531092780,2931578636846685117654940916525,1257880076069948437562737531694,2169098254481609867387779128111,2535602254864903716616667274032,3169280050826692272139925953329,28272963879476749701080784337434650545094845678269841983165694405790440242,85080895838114635157125884663571356467,85080896313541645765621162123046722356,20642754346386236096106134631009002615148560059389202212957333690447113191987127458613,51428221703612457299354410589573158450300174638117818702142264,28272963879476749701080784337434650539776878910795585461857998917014428474,10385623761771374396451268792032060,309522645611285702908025663,295005499630151183516179264,421299992196071090140541267142536505035522714437540111106834340676,15543226268587766471490527306663822068448944319273123897355006062360927781392390232901,26861197702846362196807,309522645611318701143825227,2476177510334555939558418127692,309522645665335493895428941,307094019379952797156154191,1897366487864717586851871009114236092339959023348770007001343513345639372718021457,3451289536069969060385969970122307952439291896670387438103212250274643,309522350535431527503633239,309522350427358332196887385,696982702600533162113296851814684260571995,168827209659172840849584784583012850540,421300394028676832721728811387122670154894892256677787226294098802,85080895838114635157125884663303543668,3451291182378363310420254943246580311515350875491579516199877592652664,766340221518322189385766336912808134950690730600733689,51428221703619400591857598311434437121269063321656018445704186,231612120100752527814397849740478287352681156363604718757025874608028528843771,307100955878227854523046909,180784176036588914836150370941794524159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1417777071134841739242741340540149833705533473783466765460039651443083269920697202174053701711649127318421735553564508479724777576074532742472175214200550778226480025411879961923632067000440519675680680036971845298765394968387405835999003103678169281833117610861107182463173869753939915145272312103722135084421256085756487716173592476155471703892892332269904490384043125683922124975216299990054087814727849210915309267520643789658340919002670169158728026223662203832969960934010153944637710056665554379606920523659735477800942173904370896923397670641981078175577641545501660746634838906772936186772421440165508528435870337556771199534380554492086678382119903871104912938241087780875622320523425656469402934961500508065989320781871828446095903960738184749567912530998090613964680776965511627690967913900666264434648350672369241911594344656423088866656942251749876839137879148145396059291940160893366516912869635150438727731387656774145914948388772674458914635583024165101574752967072714156722361015155690873032549154176821250493894844832942133493934040024735766384754191345910727984082974313075043153060823309815744890062426000919824437080614326368559824711823887483197421701815507784286610502657117271508152578041122631408881224521275232297707989021887905132066256082694097841478123965757781966439870479859692115020602493178575410712149431873974800721317351458141280846323233310580169850210854465933462766522131197150803212956929634666302259248168129400956078188187309249877656596816613613619689600349543512174689276470507895486271015543929447291287830018499907797643809805972843686754503238492308198820161186583771254712240031272506064242420221814489114731834668255915898230681229633893499717620189876268291812055949918122351063071892568008875706299622065413246927596172716874870167871970711473927824684761318354201857696423849305627026451727609621120070784409804071264584783336125636857109332557741750091056218484044421886049435719445776072827419563170073102208562692596918246870160918738914912946722463935224304446677970346133348917177303026597393311740153638170859600144341361802117957032026482937767123298997091410545938706948702679535158234350751814592616425578902594077926680367906089474066469330310899549636520338892644718137397818929318435553191415305763982330991732066899465886312451465539535976899582694397111423389651604262151024167590734767062400023755155222190984535232973498337050818683410404852912126640205932633731055042594337840005369014980236600994906143405552443592552435877794281849190442083967191608682781646920884967562353874375408515081014716467822438339550797042082505811162123810020877430709204833094988072169976605912731465371559238585918974626497256529821318087836118974988462608412150958637684976392917819880261174356288744950124155575955194745454895995837500610963709083281508180918578538244374642602214213642731006019012158759131064047173227928126459307112703139444360905392447015121762500844556518165127738468487719737890248196248861045474226101791354660145343093946679346951606640440936724035804831795140717740570732596029454244097660462064962154356255642629851704260945347628449152445050439765348800584748874529160608207218701403659568315545075487964238900740140724314937975257891018687979559614082102812501263172473519113732274572017968415563090096555274798089093177165275215729639197894972925180375120385031368064200925307312448527130097579199528)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [22068380863840977474162800867187714,220049884628021863718886404,276871759909884330202274821,220049883060769193393953804,166173459780896683451999504693614681101,309521760131525973862292495,421299992196071085754564478742141371359161834887513297872164396048,94231501843,290169057184637907912399892,24340010752750362258767647353642011,183777976041308259002784799,421299992196026174905152493417072847422005807855874406178614058017,15543226268587766471490527306663863975181785366975780239470400051655773890944290430005,305894243776030252389768247,766340221518322189385766336915225986589919988950146104,12282968544803012857663573828149235850707986526862085444939344205813929806134861286616392922242112,29856974723800339592255804840254529,8544979007732808844894352787957282754031806945477243231010163538826332756304486130413309691894864,3783299521305122776650426031225,24339961177118580614634365438303354,5709682303027043301730011855023843929941482622,309522350157131355680283779,421299992195915426329982047344782256056732355654961161253700508804,766340221518588974084908000235717412789687439617596551,766340221518322189385766336895882729114900296576703624,2535573241531181121590555876489,421299992196059114961500544951092038286749225901273941900518136971,309522350535479910310222988,309522350427382513131166861,766340952447857157267577967333743273423321051540921486,37339579102378276297872,231612230582628780745051717910785881961572733381223740823305458231790365744277,23041778053987071111786897221491863,2139382854588404916955612617880,2466271563903735654562407259294,24339961226686310160317237124537503,6277865082452846012008411918301118084387982559646720105636,93547390322060814377443113854424591576369468447913,3451289536069748345108393809185717191159164876952404392538017253727495,421299992196014202283739478660365868061421484618928886284580461852,24340010744287881575528233358892339,3451289536070116239821000026689351595418463476175725086147615942155666,421299992196011209128386224971189386914884081671304630934732447138,29856974723799011120373950611496355,231612120114247312095452293802948145709737002211108047799097912850103340539304,23319422840687685442986,696973397761173752458366480069099458141611,2476164204180808097878546816428,3525789855851890149130914536878,29856974723799454148540266781777328,51428221706616939290308303964431509567666300915244828875201970,256315592190391944733564339,3179143669062061910571241381301,1219710258334838891068355997659837873003960,28558900509164714061609924083752378,22717170333585490824870647099399612,2971186667128732985183248457150,19472975300166533287449279930703297,170161711111165264885155853384989744580,1043088257779883892199017674311191541175918986384780843158643377150164227467774791141977890247,2416686261453242204630790315464,309522645665370679878852041,308303831273901293109583307,66505996651887078614928819986096480709452078292434,421299992196041152740823774965571613501085838488718286976157916628,309522645665364092204719574,3451292827882920634621279506856739724315274380208702903831511669054959,309522645737417278800698866,573444381059208654055187634176038293508125881971307746089617915142106484920305628102519191289826347097599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3403559657832139785333092610360114121199593713607459117569799528673434897794659058797441262689720147615310401107331731034497131943755591427647225643105774909784701957235079520043913969157379952683786938460508322444737734733192993618538658237204846387690732423143234401025201372314125694746696982339435764369616005162915040899181773546631070998759012643658575873708386224634892566993730681369977415679059839546553684719396159847401870612316921629717769940229480204353366768252195230678941065384742276686605629876120485106325919503441498445112284800399419856831621198864336709102046700804531763529042409880926713217048166458776867466344113504714587064168588494019612036253385978614159145108591879392851567351821671352978204358853952579589148144220786792901529448931280234128685575032967774463701113048506130261697031706000483083438787935694015554528339401774740396460762750171184287487753549998999199379256396245435713952057587933149112054094393562451013838920505488589167583366587612161355511255853236633112835789647007273204837669459992825988098357131241701836253398057591843825809173236035431149966105211732296340174967206396639865198333528981181216734513148950375253658654321878842715353119705780767038436238858257821064345984120788406697513469793906487536084196428427155519339209245968268657312191684248797234008909183552636909479901698304924724912992507226185455084965463954337196245355502549707558044813374262410010047750917673285727843954837801710744586584179632466719017983909133841993373962871221491835003401437917566194581390689022402882485663320680101441711704946606396941630871215931097999969806975739344040891169188491122810191026009363278668807997499163280718888565319982434159156221125788256490489792794316222404267772165337743535616425836400612232672770912698712217246933946379740115627229822413304576768456593246269233358265268484729595502251394528142040713897812704638432353468709180090270797911613763167741691484102021959758698106198507827800458230849200440443448232390985096916757112545350650287508330037123288580316323029055799017353220859766436662169540829767066105574274589328679455070057539718568996701033088463955468544753476010495050460016131358121493072574803878368139864023550793022487865660935905147691764878356289985939007616586796352535251210443545447580921986796300909948263128044607621868364512878449565279721032870184439729392070186007570774309723545576577892328253454276987292158040324441380715943460396652487749718086647872518386873573839729781207792418352366194355680898541568836118585536208421945783240922083817450572397277417399109647189432578411370475127464347811961785539961317192497769065340438547347002534265378000358105629239923744516932350892370943394260002979362550463989659990706904734428890373439809418307197413077786168876098475731529885692502788732665556370806848600111046561472818588695961037484112064889012050929738539344257729358460361153078842814751414305089707519314449632591113399012753400278553191676885589670026785653654907974959424669782015708724778885765335182021066847424064)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51428221703616477499314618173713338622940073430185730989006450,3783299521305122770040470871671,28272963881133704918071530375971612307248390129600854969245159797929451128,309522350283232149005573753,1307904426916332338367276582358516969793289234402346423099003581673346144242557264539175558819,2466271567593102496904482954975,766340952447857157267577967333743273423321051540922118,353934872533978302905974837154210313346823,696982703006072392492839293779185393868648,309522645665315703492353897,22717259503954093588206726867984234,3070159005391055660314035691371,766340221518523639870459180050732444865031952818675568,766340221518322189385766336895882729114871709274382197,6277865082452845832335998708398044238696959894890256179062,93547390322060814134004679796416323485591260077966,51428221703616477900728032412121941978284757844055217230749588,766340221518561751495554325158640342821064310858358677,51428221703620862940999470008706610400272654880980597308563350,3644650234838800515656091738009,47375814720003722125210,309522350517454505678577563,290177175950145438522711964,766340221518322190715399990802988317741721755616976797,6277859094678095375448197831910492448830134380637818101662,30107896884559181422495,3451289536068939175490195206853758577578131447474450446163619819200416,290170534095339431124180897,275659882268902548737269666,34535439787401395216291,51428221703619399432126284537412732214589625781507167039168420,6277859094678095375448197831910500914705072592604598542245,51428221703602957315671636639984497996494812549988872673468326,51428221703619399432126284537412672786214185165566196832968615,51428221703619399432126284537412672775331639179745689114419112,766340221518322190715399990802988317741721755616976809,421300394028676817375247968339711524595791358165800072029781532586,766340221518392971441561539680762509015778153825476523,766340221518322190715399990802988317741721755616976812,6277859094678095375448197832009545789254459931629926129581,6277859094678095375448197831969922036590770845799756505006,766340221518588974084908000235717412789658852315275183,766340221518556306977683590143224928827345402566975408,28272963879476749701080784337434650545094845747623499435925489816709504945,19797890003100454867122787192315826,653316737478222401692838437111906430530694309091401801930380320691,640152701019652753355598683651447626490832422166333163023591448500,82160985371835555932458260168773759304687802697097278340079541,79750578305447070519145317030262015400904498206423089087127478,2169098254481609845396737531831,166172485670591416561054809473175429048,28272963879476749701080784337434672325824784718869074094840148367207702457,28272977366043753326771894170564981549519228321370325257821829877220679610,28272963879476749701080784337434672325824784609906172121334391592590942139,28272963879476749701080784337434672333801126348290468956701719321199419324,51428221703602957449503331085460458102434712068443307665956797,35422018535405177446334,421299992196026174905197122132053915791910399110860688849250459583,6277859094678095375449527141194380570213186770640971931584,51428221703612457299354410589573158450297664241567350351896513,51428221703621957059991614946828753691996135257160806755639234,231612230582628770298826387785053564279366131261584981610734419773265915322307,34978161645170424455108,34977837320018503049157,35418919665189675900870,231612120100673533551253785292265147990717654217379151245281190593950118748103,20608195925187789342023578628693976,421300193161421285001418896880796923809671564158977287936340303870,26859882651755170013183]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 34108067562942430151232279963058094344069997539700339161491394338339164260472138574081172412921841283547286106633308761506598214456552772881796764725183065008760794433207656675882101581908440595509833159875676141829123481063574514335860804484261959815068784169245322402239917651653003323099330579270212776101551348297109274654632908863867352419773571316793781933683606458709010888457006270150632106923530161376387805760732764131086429457191505002687332409041406191839354836119868111667484156489301903188100810058256063749789179143213226399804345509674305699924584275257304995238568030140758136234437230077279766169404819734670178836330208952986500884641427751435006228087021215789901014331515992302661072079591726329996334572622871276453919225250594512928039881640203140106628665862771171751320634759773879356444594276120302255815420920177010136192078517414324790454156839017442419183557248272069784395665343857012364816294463940769560864660309731927901585783449153217106861918600713330012743690895864922766683248181896454149350495156345803417195980668339095180961456532016078337113318554781997531020731563442462264910937422873415373329105778175968882956840853183409382579770319870702882981423461024918237699082673167055516012901087653002084691540227958989473687875761125863861873010090326729555920688854727641580908779488834740162354163564220900906024737573519671823817701960103649978744920637809453803300723085240447251725190437072525850833398915095695943612796676970560844513889567457788866516311523749890729207742865022895008319740722843081902647788078849455629859711683189896594253174013166593055643326719870947377315646837044447610018083004111892065898924097501443890757365716726165153580086309495787732987281544340521588050915574238435651161381825391259971201379808321639803985016799558992135543094548491886070309000203613244454121755533503615166267333014724246691594772866553710440823002192835030497713307699127765114168541029664623501551338838492221907817945568188214538345163712528631190626965698617843420230717608513508421278396295145127476701481571304649142813858970001419238128148498165309654541557085858182556126921563245470998271243246954325605146898074865753124765725201853894055582691927155840894537252399997771597094167217936445776467130971587081650039998779438668799977133687010944685348410798671367669192952763911861517121173854678498548512812196882524775538038964517550892237156325871896732586743397562242123315767981712861016567615196263450609942456916350776917767141356503772210428170497332552992205479967481155408764149124033866972953089010955836345158731124345863836603143604162658442218439025822911846411075153180721191741790538480494355764769367413769604527597521716412113741274186384320359197324363234605868565925606656099360597674122819620484305131022341841920728370195333871512156218401236509641192467327187089149296668270493573439952423377438425921977089059160660982955542963670852890940239699427389601557627544215336271919443606491071027553496140954809654355036323092469846287893574680474342419721577261318663101579641356064753808771022485562328187977399898974629458615647893436)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93547390322060814134004679796416575739950172905730,24015373293982250628097305347367171,51428246235525059204274767685644155827954811111888489699778854,24339485793635942417332294083846440,1897367392932894971863463673155092422724681361665730202713207030238340091707564329,4129955368135953437122886246702,6277862089297492578646822227251483865717140028305626276144,3451289536068939172495212931815753240367963732963788371957459017933105,79750578305447070519145317030262015445641395044657218362188082,78143640261188080243603354937920852843119192050874425526886707,80554047327576565656916298076432596751738790187875084222243128,78143640261188080243603354937920852847955485697200894969291065,78947109283317575381374335984091434149216587194092291386941754,3451289536068939172495212931815755899148513470535218038523532371173691,3451289536068939172495212931815742605408113179100853510390237152551228,3451289536068939172495212931815755899148404507633244532766757754413373,3451289536068939172495212931815755900122207806187506166337954850447678,28272963879476749701080784337434650554400090794847775270204322007673348416,19489294691627209460247704123832538273464774571701068507274068694383145804713180438850,3451289536068939172495212931815753240367894379306335612162048098869571,3451289536068939172495212931815753238664072937396452466128488403083588,1897366487864717586851871009114241207907932784054660545011667116032148787331768645,183030494225070072079652157845336733023941316110820851399590733733980801558737706367754567,28272963879476749701080784337434710448085651149582415923496210492430393672,19489294691627209460247704123832538273830551421677267895624079211925131151712157737290,3451289536068939172495212931815742604840106658070207105434953200214347,421299992196059116057805162577303859719598889942686236809641238861,26043574675327518334531090411823438,5709551623295813058546935834961247533507158352,85080895838114635157125880259350733138,2080011867345974132076659447647800379875668,12750606848166018045802465629104141839081397149680271359682374069889269039787405784028486808019294,301050276248127121098187103,24015492190628864552934718363148640,696982702843813119293798148591810379391329,6277862089297492578646822227251483861731544377295505203554,162184314865784846490311425783475118466,6277859094679567360750894248338364330473426667669304549796,421299992220605971050799741050125803481939351786527667485062111655,70510684550957876434779034999300330481138727830406159559205288,696970071039894946382862043457019874255273,651671232920901195650683467929349080134678103747494109035258356139,10385851581423638838244436716855728,2080042439589877204486615960854452852007346,6277859094678987432482051561788787976717355132367280185781,290177175950145443086115256,7356828743628828999465414265296094447638184094397454524861,421299992195975291264147180701071613156351830418260185910803866104,3451291182378363226596557768380848684354645448662980496044281295708667,26043881735236867827136142286561790,696982701302033042912011419088137592021503]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 55677583197306891853355509363229202379160985011245482926239387622779374882466384251511990023001946648860551038584288799613378417305073148286558020407714703019151330738226256769438945336834391277142400730985742851248533053367870658594585086199339790670370384509639839639568310895144216566753777153240956339758634093256301013418610757335860862856184160886135003246689436553925763489350208507956816650983698003074162598678622132520272096641420197520634694982830377491856244704341416526772613069326982840065677540665376320265891015949983019212310267186725479445758094958221775718045664341134909373357049328894695036837171393650766227770545423050757861889412257587034255770406127969054595875171940164570835501189953425293181057539568146635501441548225106244444657147044784511852562479195565567439260444700235809338324626709652765465723256138416420308954295451881966359326039165945339750681864127429833133973668653170299100862353919494088073365749624512225846209867390931852368682254494605769863342575879255224662886096798829640620278564074805771740525856774894728857360055176517784692348540531932167894753669793569719571961565308715355215623834311710026023934542700896563853509101955157185269041420738090713018778271778308906951477140222661256402083953080951164729216156990531774111940776800197401931128108549019567996368831644198834107417137233032361034157068480388944868254985139360151094945706022067231995489186283048605680747600871806856009072601624861866771687291774238959205363602294839238787431377334975777389248362113804730358943617217084242547305277275428029685614301876701983990532474200340312650693068908935944960993982884364945604720937711779940973382322574487875453172459967328039437394828440138933557190384511956285644235495831686448820638701889757847004825801770371727774030717201545055376261469979653176508093188975451772543590878336149168341110860355692564117900873739263576239861861045136988663862701436103701030074567059787689811670059547078619299295457736626321614126050465009963477779348584227477847505638144876130212450974850566998976804877815644880270717056675127162678803758372642825220830451803085980637723602052872059610695903264402356844092800707307978163816455926022927501889284652733818175605885772965738415377900795425903706183544953209262982701441360627796843058372810209336908322297215471043826775992532299097695803069312246937093046783382963431183537700880306160261731432082578779501039680719443393452782203433384211401184753714156750843034402804019358061928616762280831077744495811696849198984147706009479102048245400669876101925814812893938934875153632131735041651076122728762156941070026010582417186391354124693683815109146270124327510108100757792570387308865339796406288920525307220997143152417882072791309920182135263659745761485258200981780663744880361408287150491193414370263617560589487208625563914179487583845601840018009575153997710049467813148026634276968952294180538716353754655698000480471958887792186207153088488504198519779583030014097615158866630273695737)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277859094678987432482051561788787976717355152158489485953,301050276248127121098678915,20771693325832642687241608315347594,309522350373323924171301516,421300193161421298520532076866890220190914293158754194442305839822,295012731564574978445976271,51428246235525060854557138289415310071013956732602676956537599,309522350427393520863945472,51428246235525059204274767685644155795309977059554757698298629,3451291182378363226596557768380848682894014886649480467020965158495042,5715929993629097057766100853478364964383421760298113269820030087766865,6277859094679567251857213357990467915576145631947558658899,33059411797997385589588,25962128096456822802563102191657813,37783454024602115384150,270826244899602522196091735,309522350517454505409946456,3783299521305050683868794790751,24339891873029890508270741239014241,8544979007732808844894352787957282754031782425548588796952719760313046612459604976923014752805754,19797771156020980372297468034065276,1328613909814428330285396546129670698345342,2436561008569273250905637692288,3070215825937757376390993585026,28272990846016885961414174393143548609568695126962154006137937718452069254,51428221703616842785564529571599655478862193898890663618847623,51428221703616842785564529571599655478862193646689084486099848,51428221703616842785564529571599655478863227078688377939075977,51428221703616842785564529571599655478862193718746678524027786,51428221703616842785564529571599655478862193826833069580919691,34093528557769791251342,32322316867520503620495,6277859094679255041424433929266513012329983010008780940176,37339579102378276823953,309522645737445873887749010,37783489987423336539027,309522645737445874961621908,421299992195996243351664585238959795171383135843430886049991009173,302267762221753456221332374,309522350283216747520435095,51428221703615014927214291828657942878591489821646591489909656,766340221518322189385766336895882729114909092669727641,276876482852898336198140826,301053965723062451301032859,3644649025913053013596536546204,51428221703614649551804959102928391957383310750891677506773917,3486192698523052831414101713822,1257864355311836881521593852831,28272963881133704844433916528994761740767010866068095378105483072681976736,10385851542738602906428448911434657,10385237513598046985390305850467234,3451291182378387857271959737617795599306546423530377641986868502242211,22342589627083749033160663799479581667595586581885653321770034333756258488896740828068,696966750890602179998405235261374360331173,15543226268587766471490527306663866973452617358775101185826418226544356889792338633640,3451289536069159866820701307864109579986151495266344783089707594458026,305885831952633052684690348,696982702356718342301898281168583326475227,231612120100673534354845410067321481118999484151730129871011949208536357970943]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2007712851461299385414315283809070218925342021736140290205435591581182401985706082842248642149397469419442555327715394065804041198209232604796299902063117749537394370901914120050327183022264526997424366240512071069394192111544760025321097234008000199789733588266356943154256737411480841262118463662229549084317320979791788752491168323473699751242315468294096030451435588556423308318205805614755403386822590853882963754386430930799217568740419944647446665507674336329212936116704692002286329274766435775325678462661465032480983144732254441884541938620264079033020321023683827736558513416820010916353909273450418761763528412366611884276673361701504787198909590622147334764592443632671551294745250485754635699929457489641463374487875053061733926517545841902128113956504636468442068108798744064297636079762671236149323096238068157814865716469457007135804547073844565293300174390838111966871525334324594790602201117139455963093422892217829999809560418370763108741961782910748088686967800937436855607168936380763135959756141717080765353042941379058635251516013214325128066761822597627413222127020115581875897725009233362581024978201256214888129903479771632404528935944011099620816540729036667247446509789152065108818715225010682470418536519651526224019905035060476887510394386573443213473536216958663822458982408827490520762373008718196221631851169015744547105520230907991337329587749969564404328118817245757384371117049486832264875615533599578631182092514117579243159628549782297101077383531722191095502737477169244774505394361611257323581640678095187302952920753567203037821484356293438098174552189955279954047934694092152990550421493950738030718281248637276562820858520706971240339330223044684416249432493718454623861643209481698240642893265729547781653329675412413073665533466196910508811114070311858163866799932248722374387712934123907783264597785867848895900807136148997142091917344850747199841929506743748174655814136927052704507755091846144740961775306732861766552969834406088967256271929509831481904652155313807562420386550832600244740706160153167207176810529678234311285824492522768914738376602068859091333057333589035402735933503141035279234765368232056868489810845227586366619866199720219013913375509630141580184060875744348951697934140868030751676786128783031933330182590987146849775109623701854550031799092246373994155807736787253992026618330399242835750860165915832997583412184503373452073987397025096529257012203826571549487190738345046170981211868278708917071595278911978328631469312894367880914688432863116597319008861399082679157688374001942663019536501553757833901280797962786329951061054886910834010437617222195622028836446954763077004124446814667726333570058784685808151909130227495430881288581210484526343939930957688361142083805457961342958579188774500133174909360617558589688736669492108151775136691474477522757519887098601901271564550411523540281045068081328430665709654796611909109971079350065591750356957331019066904282054464080577230869229126767321745266110078600386492334997571453968203033936921800)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3070244840157428127490381030405,11419359170842272489374579214503609229007823917,23204037341696174039784774274163824,10385237513598046967382504410752157,1897366487864717586851871009114241573907839181660007495758494297423649946433365165,17971584619575858623591874509126664118514581486313301292600786451552954361998345839790,6277859094678095375448197831880781889806953648585656149294,3070159005391055660314035791151,15543226268587766471490527306663863975181785366954511131115212206278361305115496588612,479160777402877334834305760142925125789001,3783299521305122719464814519627,85080896363045946349223546603904476495,18499657307960841639601579058701649,6277859094679790379097232613720661069197044973346826921300,421299992195942366555261390120130563963153258699252629484371617109,11419359168845833832228054755657261268648502620,28272977366043552410548344967653539877700129878447459403746436358666626469,18214418231104074757456807247479603984038026963125354762713718249525983366485568464295,51428221703623053587660251281007690597030798324193662749025707,6277859094679745657818801602975611082097785496241397736877,23041728526713354999686539709654446,766340221518621646509450091178760609998676299111900600,6277859094680548664318361915311792302903360435845067613645,2104892146697024009738618479425043016256773499626099746073712184915528785244366312,421299992196080051701511059822248453285211715553172733877837276664,6277859094680548484647943034239655906719207383198197523962,14583921134703732436300590978985420355106899452621367344882746961737470022669294902895634844005249440036592528731520906623907986034959871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 647107129772407998242392202808539766748238478340252815592414418514956644113497682189305175310609709771650850699091917567778018854434659270715086817148391378519539527917040786465033681006025492414121284126185015592042587692804737690135624079619943942917009158588813231448264085256637109457909949942805028819966800991776249437533910868770202455264778955381988739251598141424898042216651879141272413921657206833851186218835168472898497259545239963167704680038001706495537903921202706328098806946042095740894542154310531241031928153197343323627498409933682360780455412072838343466698212986797182915709407618658669173257056797953641100105776853950330850362066703287799721203058052647854615086942066206637207175170427095357958334887704716106999233502431466088500999420856549417138012723696574261851937977768316673682384270816143125731512309566142927581683008522709017161394001060686962409488711350822490931860244620631281273798312497316191562387547663874933652530560924206087481542087809106510614815260269082065814941974737837924653059890204863645040929741485975267713571228171776533650608500431945420580900683604221439995901251602208460234301884359295038966254857193463215770795489421607073664604449044139096855586266445137821646943040381895389103103469377022657253376376166837363271143854946710325143955042518125499143503334919657289679448182938123264146806634763767317749312884147077828734991964947887147234171185214109740761463549106398751213203717045013698059018697147095836209965560999266100744967669913771569304007536562607628947973469415953645615396992961651899454421565520214312624888059591022899639906877719601769690317780526708035843031042813728070225590295061414757574090125297656624416955495557540935712669034860493577844418609167276328394174380759047727373711105131856330043873364642680698529070881851966590231099137711025376794740803070665651356341282319695210733037344428000854035663052810192104349881978005566677416567966748813484034211673982801542089504360786260433760062644019631332263187987842363014167648859798082533455519018101071542376554631126773486952690465783188934816654568939740618250643382447072043595760954277517502532334916854626802315090683992423190492372665274732756533014926258651065436429973635380643335032346908058232958903860867140302039137708228710365396058164728804553843372563397055877049605833907695814924348789909625653525432200338492881735097047044848685723417840972388066457888283192426131503613483577404719404718652545540644602265020321834213963302148632294078573712412173533225971276250286705084339450884304288481890988821311769579263393579195789732316158166475759832255874089992434366588095053798395045515752897643760142082356882280923058119969275773877288336909943012362030094113984388074443618574675647128384937768387302479724765221914409366076117960380134666894461139232910291637348826338358059841718416642838718193280907466881764336)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51428246235525059204274767685644155795309977059554757698299506,51428246235525059204274767685644185542146515916611881414862453,6277859094680281120727474366297193652377033035733183407738,253907698650631608804507435111357589116,51428221703623055371899539576505225324944168095174172580161155,6277859094680548484645948705408699114399223967808133965573,301056327482821820817909510,6277859094679968806839550797637424848345008649992600987399,2476164203885642158507863910152,1219677024389283267093609839804650337019658,51428221703602957360300350291337886285158405975261006690952974,6277859094678095375449527141194372107289727610467719751445,6277859094678095375448197831910492450748595764303611471641,51428221703616111053442290005846565863942251652401636613990211,51428221703621959245671541399316572561319630882909430630754119,1897366487975913980685945043717183769679444099622277032907137792368877178463364941,421300394028676830528941110279426033215993762039573058317036988250,11419359170837647545330982730990107906921899872,51428221703616111053442290005846565928020485306449197439821711,15543226269498687181483100083229420550461003052872970206893315185919754633694822705052,421299992196077071699895576787768604101315424781028557514710362041,1043088257841014752572409670728248032843543870910864246290337943920606722153563040134984542141,766340221518588988042207653688221299911108741185841088,8544979008233592897555437454218755862792070836166591599633731848767485203742662521389460734388186,51428221703616111990100814256637779641938417720337646314498011,15543226269498687356739208465011997223007225558050154012081361700795687944155636344831]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 375990197744583017085454075847565302155125213320206923385196924882597749719808117011682439852685763308051585954291235580532258781418609393065424596588676586984186856622450635241497663023646316681043664746175584733998922289668352180065734869585207096983644908074329106741140472679931266173581508609914258643494075187110763111142903012604338770915805968847278222785530360665094281801057655093499496801828886555364125742531445183684889413559478415619803378527001664026892764797202334318182575880962469731539971177876873755714449345254248700179530503250603129689341933529898532337684371077498725871718634988478385322150398939894501578949618992509659554590979300580020984175150495843231973945523282652779948650950867055832280146702087148033846479697739982342032889693930781658083749120593365961452786968746051008609787350902036741793105780122106140950874434314523861348951777483607958868286317328736128529805538108441031357140613818619147560539664501221051070342921896694020701144203691062837213671779375206459754674228139336738797112915799014896932370668803348994168570202735967428232995029668759715360856191969549294749156973437548502291541363529655739772171787936672421597333864101486620701995630256107372609463619630354208412544445325813832463370273546606332017099266453087178408286584922761858401131447242086072570386996410062411454781767943875428592285604722854622613782710612428595265520563662607235977095851771326954231246456732165874567506641753249070131401376516930382859643749813177550168281960288299130229829985983985583573807314299297286747032194756056933231631714333344685045361798190050757571719745962087497113804073938325539121716297336057571934528112384102371106340085983316871743337723222873327341215000816602964590145961884050096610298514070967034801783190447671151224974812324106793778479524919485538308012338470580183892105022891647322933040790535291763448367813905426737482835155106125262459980295300221533248726300834213685426884405564728078148618670825909788690441966068677989659880197525834732855566842718551106519234163501314328538322594628983918847797701817522863914122852186670324388426506509879705120919617980865805871416781727697204296471101882004362253579390259992302382296561826569560819018139094022661608298840633030523856771018475435586502486800972963003395185672708144156699841062551460946856797846581051735041348867295136128518413203817059849151109591258227001494735239796022788977883706911216564429908167354330755819702832385101407388077355867170974500772489158330476920753725143851785041732882073683354851234300719013560197018271593642556287372811188595164982124608582599733890318252473492270878693449846142386986678859033112614250565749719944176362135234304191926309971500941036944966337229540604433801427367602981013759935493510383085704565376563600062214488137782680906911075100775431343249021206608961922951824052)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277859094679701056328404541729317122063263141161503467575,4169518676132065392554065143865,6277859094680504084606036337005570895336399303600367380549,421299992195915426329982047340792218854244820584357842148305840341,309522350283216752083871958,51428221703602957315671636638523976333298411580889805244606790,6277859094680281098946744427365562158975250545979457186120,20284846164660239679069400882587977,6277859094679567251857213357990470333869407796685393799550,51428221706615114286644031027101342555106375182041733093829027,766339125392388233060814461576395689101772027098573223,51428221703602957315671636638280547698795754845305594899605970,51428221703602957315671636639822050547932118488022429326911998,1043088257780239650733077689865943207460581921915422839012968943666339712058653400080046631423]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19395514365237634870759978553859542737979160451507851646773090252053655211875892129410564033619719238051831370993554375300659131599564009374539998719236583422434014249471986003039139329621873651866279858464037199499307810950873270949708996338958458525179290249243659674802896575682486351014269236194751993452349917418229217375394845227964477319311218551868894161469925122246849131558191227970383020785485851001356317223930346914895976051997861857204102565502372261557406940291986594082701945075896215695409862749662431107450724228140759370113223445057801095652288337347577977462805787650988892798779301493076863614183081117370210743691574713964175283850276660216575942324324942919857138201394784849989949650318445244122993454751230923738099012956548218975880643202573967996592690072460279118322727501389924765598477574472661911901794374136938122334666922296489694064399057472035568601951941093852666377243203903895790455378170094403148206474846141296421905513608763999029595082336465698007797239065445782780639987751141176012738118376129323105650356443234711125686875017893655636244752600722294620514960005210727756661086358262617929197703718019492487100254620010862205133549331049824704508976143676787930963459432351004876931778592956555315468568207307769713676535242655674010695458691203419908891309036111412990843495066797592180917606465378411099997018300176868158067361315963510908315046203877416670321808300539810211925549028106784182746119745912604686304417807898487432549409193273461148866914341679887845733614786116320421463521247752121951649442882460332989792160914460180944417565689721779696902482382836512101327896753607244927046847393822566942140823824073748112887066041643357275007064564752985440874670782675810925390758444369799782432382636885783379889003712715791353031852044884972630852455118446643475284429847200187105898135882367007617376666311769644141431447927522500887109851065926174801052003417359074447659137601185894703236805236696343604712592846795523273246993965331042964458340088589410331778760479280174481474928600284630924515016756810592261596103838841525212720357386646494469210947812041415217038404993667576113744941565126810794577743902516972622989467400554771925589059496379276434133592929533848155126535941982586283762590471588278379586414909847260751357323721889315301583276132611740546266005537426501541477317297087979643797215549424725308971022310142819956173667129352319633065995173772069891126014556585098522510015899822432046219184171669724445441032222905609255262424071548341964515417115760514059126670249569682957041474166794768060508637692736145754972303916272388784066612035707908122056739489571055051510281589464797693427261554609360637107708049581967010200537838416984156221724014603203867865460621631120555679884362200793834592325828297626434837307498213)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277859094678095375448197831821355920263153658840528726551,766340221518463750173881094881162890934123961613462041,3644650234838872595242509937191,6277859094679790395439426207898309268612900875963523312171,3070233958939589835101693487675,766340221518322189385766336895882730700184957597166147,51428221703621957059991614946828753682323252960717876593863302,5274020775876254605336801121708684,766340952447857169895649625001330843279749667250678423,28272963879476749701080784337434650554400090794844147902017295807863368345,51428221703622689461206987871510739472918233025409296372771484,766340221518322189385766336892255508934170052721027886,421300193161421285001418896880797167961231624475394771246388259668,766340587072447824541848416412534649991389308072667995,212697088056368322577590852583236283231,51428221703616476428857070572760487767563940710462317216574307,6277859094679032033972448623035078312335655947981210692463,51428221703602957315671636638280547698795754773223811605867376,696973397761173752458366480077894745860977,23318432048769663937394,51428221703602957315671636638767365249763555242929182867368822,286549955661304589926706039,281713662087026933195385720,51428221703617939580771324238265474777122297168340443426892665,51428221703619401350017597523551156160383632723140437431200634,51428221703617939669974305032387967343265170258933889450814331,6277859094678095375448197831821307563230369080273831635836,51428221703619400011972885611713767668240536364238747072375677,51428221703619401082408655141183678461955013451360099359435646,28272963879487597734496720344491614518826186193767805881994841228972043136,3451289536069920095369968946135915525268287906502812347826621587041153,37487819466748268161922,34979134528229899414403,421299992196077072066341449114606999231784800087398169988974947204,16677027686300771462022,6277859094678095375448197831821307563230369108861133958023,421299992220605980185184974368269042254946579735108765008004033416,6277859094679745657818801602975600195270695868960632384393,51428270755453713058496501419196778403412431813052448660958090,421299992196071087946816940185007461393381867133512191787725138827,6277859094679032033972448623035071052285971121392441011085,28272963879484383662221840946309421287492572976453407455004051003354819472,231612120114247310086093108629847044255762033288982418900783223948863767227281,6277859094678942830991654500542504909412880527946417089426,421299992196071079908557934865041411273115287193955583680096152470,11419359170842272370527497968508797301361650583,170161874024156651538598299407867456411,288967659726609860668205981,51428221703619399432126284537412524169328138339043627125091234,3451289536070042584252240059846531963241764730855581569025542884076458,3451289536070214355466998795800544069763473074487060125010507290553260,51428270755453714708778872023130013686537996573088290754702255,231612341010570329394170393591261808643363285372870879548948654069277573163957,213351479175073726508293563716667059128,766340221518501861798976239989070788890187105978723284,24340010744287881575528233089510357,12283147805461143257694118812338369982052580089204792613974791103498507753047109759092327193324504,51428221703602957315682526340664296302924384939063030229937114,1897366487864717586851871009120238115125758899599394759699341177578623159449332721,1897366487864717586851871009114241207863293179371451964097940945529996520815635455]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 38069891100741957881665326251630213657391515462426561691229108904947594771116910939223031821899570633246897180383390509367860197416141366676733064306395841622374234764903817335974928811803735965257135862236042354742405866379847028408264661294729665226091126643743543968432486517523761156716479718898257270209773396688571740324288064819643043061214152366859508635338148970902521699139376539348477796910214037553065800824188924694340020459764071059224396597705169943827318585504640013899914250006233346710930002125304461737329358046654498542771516518667687808576940932666998258744654330124720292499454469556889987248230793487044344108429279795235604278395958331066266216089370555901476072479337264122157692494633336217932558367573461420056486077718077947866874991792194409449780721358998281835026904250227259862348677561172355220560771868216312324934903893600037213761658264231016809557612935066479363044374297706756845704813735667935082469239652389326046857415287990994868256535285753021709281529156082032391438628643917520656371024508622806313837174665851711355869587978055964716483033981144135603049032915906527730193257367782615644714415955313913137630339037831317354074291514825367939815410321329068825420513262309030267199353365356091023501913899013099592532545524406035435735607611749353442072827959072788698402043478748543595026945321645881823482465247226652726704056530315151404977356401002038032704893624576872351735744354087313911815966408016221954697537648721305883573657274981253100883717694649183000239171478979884728440713459070672948009331648358365207404757272152745972278865020782166852258403606842742657103643604189466180292711291655244123007327446738708966437028398047374584079291896553079366645387164461043575968629955849882834543717961321408615682413962625315235206696488925703771075774193230671590942189729056458509886844113918948970570893837792022257036983867152445007408762395497601246398040129118589310410398092677240632890065334187604290085433039239690513664481039147204819748517859093151891718898470464107618677585538109344829991877578205214324183517787925200943652544486225809535041843010991872861776489968271899174282566737352290692132023879884268644433780407093081364965996468862969681783120771282527103309545916072651190721689080934481332564186636227531260073655162098572436457173184545370469011582958914335149082543326581041977668811498346506058578308124311458724909560207849452374294221926702389953881081843582681525285529239343976646418198720583561062851605792230470571184334652059190229898902282514773752482004900984408739675798476795532148266401070569576550176193688590346248612333498348603602390053771954659130063126626520433199420520549992303486333965167317266191018787774841299235076172960948360463738733498450667101303881982677756454578764678468257371886506239862446182514825280181215961158152226563411098961758724642266288190855928540516128747788871567898828455969371031452925164562917336243197870058146952086901930121251490383802602979588734449165511157351087637469197473734740038170655506561500034225684738811204877566911408346441468709962666755727595728518183312321678249320328)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6277859094678095375448197831821357136125075183360677948600,766340221518322189385766336892242522300234771607760240,6277859094678095375449527141194372101386769537666988813776,1043088755346376356527668848539110811012529175395010559192068247755738045493649697479018196447,4697651889327333826962599527711822495479698554076929788783966155349445341871296738736100431266595063993249277,189999090397330996403987584657669981680452220288461485381980214847119943284273995007831551]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18145705287660231825752905049986777769322927580595236451178883041569099453956251375682972051955056238747118446484186947094078870089497419743467065860334911545238255939332866137602573488083123710046923719994294023824888119681120044343624047649081780800367076548633321791537607053819544097898288789400500601878138692621530705566650615089425459330327763264881174468391211849759884178465758061094793665702709075401266869638951198095381491146198461953695619794073013711618117452392894436038424853572258530613963905914745446106619084889871514890236369551804735691717969116788791098690653557264408516162518455781139003604742581880654006397608408690177818143769049489473665672205785253021009078358020176386746766138536564827351422258144682711703463834945781569529168215481321229355465062870578057250748367661526489834305131051904176270485102153468556064329795138758902652721235857388377022071151270601578354986099950904633018977961461087352837720919370183781623221836847163127863891116417819140301186761777706885338260020751877037235288509264804718706834280450321849169327320375246556971628427058891623172768508231471850743563575885193630225678305164771136312626192905676275416672760354492923201944301316352718549835261732390482135280024067142144563884734670495740497213827766801372750489256427326257760860257918414221985867516215292199124892417142431699738039288956615832474192603707949461797745273359722169924829175819912242151837099352102926478262953540039192728263408051059501390271557276186929188716016323738478493369133827456095209082552275282404415773215171954016606943612667644297234858540657956898704999956314298525308340908448295721629027671219236965292172338040445402560622180255874019827688578484635002647353462375630109264835210328078237958951590885251809516846026040919953869689155158204442585318843463306358898320172732717330914107483997983690537976764906544248983592270151741111076616231819106228920773889726956561309490896057854217341956619636513985039760252762915066244279365832199313357618294843256258063326013174398062108097831106884210803239442212082454246069217623595522680886039363145479625244124478638808485347782791439265188759358032742751010375485492875372270397034797861687805254668833332817214308401873385107667629981007757583440397233048885053770603035895994924810319523877517755634804211350607555411810698896206254765575144730829632023900774455842285948939710652360439130867975131217394185148196024513134497539119354762383422589383900583076960666648210212127391260663116960755203196488296987821222078094356320245437399925289559881691868352385205717241718732967031713046436113627932961688430660907320305836088989369697131275812761357688027699917255060539269144028678720959709933586494901965973014638503108990616786124018023407861342202115526761127371768647459447571378603048)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547390322060814134004679796416323522977877372570]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 155 s15 11776 (Replay.Compact.unpack 155 11776 259067614225295729227384488929130634863318457080059483256365273919288724558714648500369606583215197585930784301968310259378148991106202831994039607054426762152866733031581159086174392328166104227865057873980351685348075272980639956826238244924089066020275663026180126484938871903634500606411893098769924449887120846559923909895142844627213986251747272268350697520550584967385794813201098085216358166547472413972502957276695349040160777883775168734784145319405074804057137805384210504883049531160297616472716747311535205002486363218766250446483685822416028463601879950267272470108373285278651700334206906277251371579395304360332250983978006752238519329166360880630296689705151795159662287628663281514677171781754711657265738892814522660937377245210525343109361400346035182637875208456350160002253741151827200891542120154572254775130101)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 131170726089147252634746462593108324338221393861279489599737260280252356100096 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 11930
  rw [show get s16 11930 = 131170726089147252634746462593108324338221393861279489599737260280252356100096 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have bit13 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (131170726089147252634746462593108324338221393861279489599737260280252356100096 : Nat).testBit i → i=29 ∨ i=41 ∨ i=58 ∨ i=65 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=249 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (131170726089147252634746462593108324338221393861279489599737260280252356100096 : Nat) < 2^k := lt_of_lt_of_le (show (131170726089147252634746462593108324338221393861279489599737260280252356100096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (131170726089147252634746462593108324338221393861279489599737260280252356100096 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=58 ∨ i.val=65 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=249 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
