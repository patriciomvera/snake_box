import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 112709673787525) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 44531361882121)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 45631276212227) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 98416425328771) (.fork (leaf 98416693764227) (leaf 116008879808643)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 117108257235091)) (.fork (leaf 117108257235077) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)))))) (.fork (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 118207768879251) (leaf 6715326495144419672198))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 84626873552489231146975240)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 101715631349911) (leaf 101715631349909)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651)))))) (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 15944730714125)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34636831121431) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 52231030431771) (leaf 52228882882575)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 122606352326799) (leaf 122606218076303))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 106113677861009))) (.fork (.fork (leaf 8264866511433774596240) (leaf 1335331)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 94019452690563) (leaf 98417767637123))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 55528894275619) (leaf 29140078370853))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 125905692565667) (leaf 125905692565637))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526037914533249156) (.fork (leaf 8412526040113757855876) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239321546787) (leaf 56627600613411)) (.fork (leaf 30239724216359) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 127005338427555) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 57727112241161)) (.fork (leaf 57727649128457) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 25841543503907))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58826892337187))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))) (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (leaf 59926672416781)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304007577771) (.fork (leaf 130303739125925) (leaf 130303739125901)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 25841409253391)))) (.fork (.fork (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 97318524510351) (.fork (leaf 131403519221931) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 26941189333009))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 106114751783085)) (.fork (leaf 132503030849709) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132504104607889)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 1515577) (.fork (leaf 31339772813353) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 31339638497305)) (.fork (leaf 136902151184537) (leaf 9150418326558640242840))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 105015911211163)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (.fork (leaf 33538661785629) (leaf 68723570810925)))))) (.fork (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 34638576082975)) (.fork (leaf 34638307647519) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371806279240076607646)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1581121) (leaf 106115691389105)) (.fork (leaf 106115691389089) (leaf 106115288670369))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))))) (.fork (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 6912925767))))) (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 114912455614661)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 74)))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (.fork (leaf 59928820162635) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 1728595))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51132995625029))) (.fork (.fork (leaf 51133264076869) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 119311307530437) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 1761367) (leaf 52232775721031)))))) (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 47834326425623)) (.fork (leaf 65426780905495) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 53332287332377)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 51133398212635))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955)))))) (.fork (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557))))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 139103053766869) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690034719)) (.fork (leaf 53332690001951) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 70925010329693)) (.fork (leaf 70925010329689) (leaf 53332555800657))) (.fork (.fork (leaf 70925010313305) (leaf 70925010313297)) (.fork (leaf 70925010313249) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 106993846205060452603936802) (.fork (leaf 133606166798563) (leaf 133606435234019)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 59930430971973)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808365639))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 57731273498665))) (.fork (.fork (leaf 57731139051561) (leaf 108807751488355205487820872)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 8855486620552901755048) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))))) (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 110621361578709332567834702) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727329415269) (leaf 68727329415253)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 2023543)) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 113039213253971785714155574) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735)))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 136905775456441)) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 136905641238713) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 67627683504187) (leaf 67627683373115)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889607277) (leaf 70926889607229))) (.fork (.fork (leaf 70926889492573) (leaf 70926889492541)) (.fork (leaf 70926889361469) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 116061638510497148659695680) (.fork (leaf 116061638510494949099438144) (leaf 3162371)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3211529) (.fork (leaf 3227913) (leaf 3178765)))))) (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3326221)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3490067) (.fork (leaf 3162391) (leaf 3211543))))) (.fork (.fork (.fork (leaf 3227927) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (.fork (leaf 3375389) (leaf 3391773)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3490079)))) (.fork (.fork (.fork (leaf 3359011) (leaf 3391779)) (.fork (leaf 3457315) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3326251) (leaf 3375405)))))) (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3408175) (leaf 3440943))) (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (.fork (leaf 3506487) (leaf 3359035)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3506491) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3342661))))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))) (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3293521))) (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285))))) (.fork (.fork (.fork (leaf 3359063) (leaf 3440987)) (.fork (leaf 3539291) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3408225)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))) (.fork (.fork (leaf 3195235) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3408231)) (.fork (leaf 3457383) (leaf 3178857))) (.fork (.fork (leaf 3211625) (leaf 3309929)) (.fork (leaf 3391851) (.fork (leaf 3539307) (leaf 3244397)))))) (.fork (.fork (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3539315)) (.fork (leaf 3252619) (.fork (leaf 3277175) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3383707)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178881) (leaf 3277185)) (.fork (leaf 3309953) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9664782352))))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12214255623)))))) (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1105999))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 1138767)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 9664323600)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))))) (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (.fork (leaf 10603847710) (leaf 13892829214))))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 100067101294636)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396))))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))))) (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 10, 30] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 30] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 0 [23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 26 0 [30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [34, 58, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 63] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 63] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 63] (by decide)),(m.upC 47 0 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 0 [45, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [60, 63, 53] (by decide)),(m.upC 61 0 [60, 63, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.upC 61 0 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 0 [63, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 3 2 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),⟨(m.bitC 10 0 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 4 (by decide))⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 44 2 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨⟨(m.bitC 48 1 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 50 1 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 53 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 58 3 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 63 0 (by decide)),(m.bitC 63 3 (by decide))⟩,⟨(m.bitC 63 4 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151735020720144,151736094461969,81369497767954,310099059052563,362875617185812,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,59379265671197,59379802542110,182525104853023,332092513292320,340888606314529,464033908625442,340889143185443,393665701318692,393666775060517,464035519238182,94567933251623,94568470122536,376077273894953,393669459939370,376077810765867,393671070552108,499224186818605,19596021806,27651706927,23354118192,27649085489,57720213555,62015180852,53959954485,62015639606,57718050871,62013018168,195732667797562,160547220000827,178140479787068,230921334984765,230917037920318,459649822396479,477242008440896,512426380529729,477244156055618,512428528144451,459649820430404,512430675628101,477242006474822,512426378563655,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,58794152014,63089512527,63086891088,34536232497912903700562,178141555494995,239715280654420,204529834561621,169343313154134,239718501879895,204529832726616,239714204815449,459650896138330,486040249208923,521224621297756,459650894303325,486039175204958,521223547293791,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,59867893868,64162861166,408630210234900743977504879,32174977212080062009456,208931102888049,195736424386674,191337304133747,261707122053236,477245766996085,490440443531382,543217001664631,477245765030008,490439906529401,543218612277370,490439904563323,204533591281788,490441517404285,486042933760126,486042931925119,490440980271232,552014705430657,490440978436226,481642737930371,427975384820241810414702724,34536448719079703908485,230925093933190,244119770468487,230925091967112,244119233466505,525629111111818,512434432610443,525628574109836,543222907768973,525628572143758,244120844341391,239722258862224,525630184984721,552018464051346,521231599505555,525629647851668,552019000922261,525629646016662,516831405510807,552017925083288,31947657369,33021399194,31410196635,31409672348,31408623773,33021464734,31947067551,31946543264,31945494689,33020809378,33020285091,33019236516,26577834149,22281818279,3664450022650534889795930886312,66311590057,67385331882,65774129323,65773605036,65772556461,67385397422,66311000239,66310475952,66309427377,67384742066,67384217779,67383169204,60941766837,60940718262,56645750967,302267762492004626020765880,274909317206201,274909316681914,274909315633339,257312835670204,257312834621629,257308539654334,556419732115647,547622564827328,547622564303041,556418657849538,556418657325251,538822176313540,261711418069189,261707123101894,560817778692295,547623101763784,547623101239497,560817241297098,560817240772811,274910928015564,274910927491277,274910926442702,270508584964303,270504289997008,560818852565201,556420268658898,556420268134611,556420267086036,560818315170005,560818314645718,560818313597143,552017925607640,552013630640345,379611858025047785011482843,33945864616760112255198,33946116849130403926241,374793864665728548109258981,2525699939344351588941450088679,27451673835331179581674,309522645737434884140306667,3367337155829698736959615799532,1851340786573205404646491160354512563736813,311907879299243541086212335,23909610725211147210992,2416152818,4026765556,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,3490025728,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,120960507810063,129756600832272,116561923903761,116561923379474,129757137703187,120959970414868,129756063437077,129756062912790,411265404080407,411265403556120,391704363136410020340699417,391706724319651455163306266,31289353326164871090459,33650536567599693697308,394124871286943072905269533,33945864629959086248222,191337842970911,200133935993120,186939257491745,472847183614242,481643276636451,468448598135076,481643813507365,472846644646182,481642737668391,226526510551336,235322603573545,222127925072170,508035851194667,516831944216876,503637265715501,508035312226606,2525699939344351588937154498863,2357267556681259372349974155568,110874169649,37635807919851809476915,379619974628471217820340533,2079965361398734984301899256119,111947714872,110337102137,111947911482,114094936379,473913975381508598435877180,494455678061052546466844991,24339961177119318538449310005236033,2060145022143449308805405741378,113021456707,82956423492,3050424500902124420003460845895,2337464144601039569515252420936,301056917940763964056211786,291385511383846930658562380,36750364204313750999374,20771653705709708026163038458679631,278084965896596592349352273,302267613945190947773813074,3268312835528038054057002471764,126291426936989628764777006963582243159,3050355591687630447788254073178,84567363932,102284235102,110874038623,309521760167592166357209440,1709784646780773366659653855012440492937570,113021522275,83493359972,83086161844304760700203810415336296807,478750269027835068952154472,484784271504135513069195626,37783490022612003590509,2198811231504886504404969623919,113022505328,37783417958417406103922,2535592580064073812629827588468,170161387127468202615645079795671437690,470287788290532664729211260,36750364151517326020990,470277161668759962972721535,67797605706495997883648211980384342403,2416744297419774144189433155973,309522645683402684265075078,20771653687573164220604610439745928,2535609512110035015818418819465,105505788301,309521760077451992008266128,170161387157184808187556202357419348373,111948763542,301056475002715806500065688,309522645611327497235796378,309522645665370692764242331,309522645665357482517565852,3050424501049752422387882791325,37783526058004213338527,37192671763905632932257,111950074274,102284038563,3773381483992414502928971338148,2535609505025620494823520702885,3525801946881099906468214346150,284130628156466261864092071,82956292520,83493556649,114095002026,284125610047548079492993452,295012731672674566863458733,1881880445346907620353327534510,309522645665377284733538736,2466266734841771506305476989362,2535609513438380752900200042932,3050428136091370625695795515829,2535609513438380695726400180662,24339961177118580650671964993720761,114094805434,3763492480381408740881655828923,3050406367162458202950262493629,309522645611314291016176062,555392668548685884668290331002590109766080,33650104160455031427522,3525793483219698919142050632131,23204007592449161808782309384982981,24501695552863879513411458949484999,25151356598886822673028004585443784,2357267558304590876233798455753,4159629665732441675994727584203,24989077542822864908519858592584140,70456386216624323759461067773664432592,23041728506159402222755218484400593,111946928594,372358007887384040822149588,115170382293,37783526090996810486230,3050356800613450082208637424088,23041411585044945912668983036088793,1938453072505124126963317885601132298506715,479948568225676996370371037,24989077512599129068293976579412446,479958604479581744309408224,400169500385016218778800609,70457359891139638563532955323616924132,115168023013,4248716608564269051576838656486,3060294170850303987673679401447,3050424501049680358194627777001,116242682346,850149667803512899302811874967181536474823368333234687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1724665539696158787211000447825016704959736986190927745507229984577934619487562098185242315025225123525575561231623149129092365123217492330711245666871465873838231882377350840759378656242806886620605132487166357613680717309427146938126199205363200252975687465341214069191556220925362098023289713833274991781940843045562073818807301431815484866263878731415132524369409248822515279840147439710011624248990546562506485547129344746311860321240535463730695679062976563885250041780805130297546188951378377120910634675905645081446700454794547988054841737913781160741102532927548462369806008383437771567494850258408926622938909007450803026737703271190905359626119523354015814114159909561082470479764942822715507632135611856668756377005229095396541339133866154159775314425015295531980417915612212095857236066033910910540332597889011731935100273676290200079965185938576990565854211274890982886185269925096531203971574524307554937601495220308366105508133317144832636947779949233495231438361453106606645909018343604259605694287722473167050792285038716109071215090717217034351113932119207489386785432852886612321964074739670039672524162772067346479115864325480916890551900055477812806816129593425185289441523003007609805794118438216538609174116098214410887726014731007628164047131466847401096427279353306486634100276283702985270083135260446234278268663301624350461361868635428044463363160243495212194107938100876626828123130181063377463339114450421739632204647715133298807529762188622584558464043831688057627974697300234801580361658604696565568067991878452688016594739032662322827202178265498683489408754175002121170857446212113658680068249337566466324412770630349479126271747717434083948301615998408235463031737220747439059000853841981137161395473586995422915626569817799761073916006917107137963079265329473273296340702583882602152348245522865194039947433671064754451615138118433802402442863700792902502281491394039632217048526618858019218556937766810572621620613749015512137996426794581356114727385011787697380774870840583559207816879053103546137316152844435995702154785416953134395056783152490658893915377109118229567959115643825664149295243055685961693736072840419111395568903782977335256529379140568480210282681665105111283829838134350396945655783963261385849163000883183848008955246188094099086089571308594632534132930231629802554071528504390815707990406890192633270529318613690311816454032241680500804620208013137430667985617047873550549738479523492578269204005863259490896595129073734913646365313590687108326391947440926703538312616033177725794835986960650229970150598480343744307361199127171938406302292565654768829875345223511906487443774385305525914143610633512018544470538791873106848311184638876578782028635469387107612530220835508988400880411744935365169105268710099184478348782216481537500932457578694488582977568514343441492933705717351593741986528541231544503521486830697028257075957185421653432880421469530045047552263794126293884878796625912561029872165378824895813755544456074658366662581655065410714948181358592797792550969916354257816798549875386840654569690734391252065770658247936856881175277460540278083994811028259276586879527066323704957222964226797422657193733064498992328697783301675580668097268389180049066870549292787510886104842244076508072288640080917769146252534737417540591396699113077834983540122440112177831210744106540072772863804509802562292300195508858888081059198958725941831680057254376339738700408577807344998743654397322717249139023380704769530638101879445937403415298880112410714218554943898545807279118658029836937417512258266389268600641335894757580667425708076363272400674956264397171889693105062511101491988387742182166909812495170762277891162803111215202758778047508367415999954782321587048212829785930782173265833771113999972544098724367911458205138225409640374162266760444083173474988935571894536494596839044833604706927690162410568610045804243989086097293450326760856665734300369244730958345166115053993926555153176342231272730527533171501015753299873318227902041631858943468464169179223387157260295083514594959170297932194937550672535976423452328402142100693136956845813220150648276804900089750890487371798838128492594475175984503230215476569073297542111695278330464726056260978964887702224956323012645125319324255786284942528513235912554392254010595741791540047098749202566498402536429153238750421090244356997122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3773381483992360453135567294998,3060338910847023991884305273367,24015403004544226530929624579445274,1938453072505124126963317885607733932200480,1393945465239438608215510333148650835710497,84567101987,73112570400034631188710815710216786469,22716853402797709424417319644860967,22717170333583424789525594194350632,115168154153,3119720129029576518541408604715,2535607095586705468456820970028,83492639277,27585315141253940271372237661835823,2773151319101256880726643184176,116242879028,25475914766626949163759140548284981,22717259503954093335991952253424182,309522350517419321306485304,2535534551182082505856134976058,2535602251470738844641315820092,22717170333583424735482398665904701,3080101211478870072072065389118,3060299007143878265344639767104,102283252291,115169989188,3773381488715303467134850044486,84567298632,680641837828544599656069614922436250604105,696981374102783336583550534367036677165642,25475914764209097614608468057952846,23041728506161468258095874416710223,84566577744,85080734083956028483959120700346536530,2773092081588683954088936247894,3060318349957280364977865232983,3367345621852282965716307153498,285334240503053923020870236,4119990187291991602618944328285,3763492480381408725488492253790,3109780340941191465814249509471,22717170333585490824875045145940576,113021063777,374776154674522877107835491,3070166259093691429063660081764,33650104151658132509287,2476177510334501825987165655656,114094019177,113020539498,110873252459,25151356598887265412911167240442477,372366714822651027402134126,309522645737434884140307055,3000909317625070300434263118448,34831632655246777520756,3451274724721270553205731682835698885777132810059089068650201151869560,3050424501049698372594478256763,111949288060,3070233959382329738058779628157,374784271350003903954096767,189424401348636873194902144500269453957,680645824944624516937202231289189549871758,489630011036498777707057808,70456386216624325530816945786311742100,9317956058027188911068416241286539404453251273538647954072,379620269776376397172642457,114096771738,23909826915584906826396,33649779844097590301344,35420667275173707649698,36601258895891119215268,26861378024972473799334,20284846164662158320711406885868201,23909718829193849737899,166172485690399667443894345174160052910,34684040540910610682544,33059484033738884518578,2476113429001218344082526769843,23041728536384761322409794609124020,32321614270791040504502,302259497323733320948093623,37191554706249824998073,37486702611429177889467,436437274973455094019986108,470287197922664710911759038,459410703171527897864082112,22717170333583424789525594193957569,680637185043761743939122031412482794525378,374785156793719442012574404,6277847115115976994405255962805680772476873487225900143301,468280382616925646485327670351186534470343,6277862084547166471115749510970387673444994981743595262665,6277820174524876162076278207600635347596952308293745677002,6277862084181568032548976793132895451137708495716865708747,6277820180006622480900506057081371809870968920818993500876,766338759927656110901463569662604526209950020375843533,766340952180112107255840875189853600634479504274657998,766331816768990064801486087494851943386592942507332303,766335470523056172128451929638749431755433707024847568,766329624471954365426126446243025296984478021954998993,6277823170969500238467589490301927770801580794020707078866,6277847116212326267981001339474226994382574836819491197651,766340585778863062844587718183695338528457686902543060,51428123608937181799329835780386271031761790882188539080905429,766329623847457267312482737567378656584949427279401686,6277790242971700486103697532051899705685796153400639787735,51428123564036928051109697810976647618740651096765630832874200,421299188530865579959871204843778443160781546156937433780797215449,51428221667696786472432106413943136639617762693952606908977886,51428123596964925761713518111259096974963110571387977724760799,6277847115115976994418549135447047646828228152574302130913,3763492480381408751883483222755,30108185147923100734180,32173968282603196322533,32174472685761461818086,27451601799733551108839,34535655966782998516456,33945288098829449794281,26861594246142497985258,34535439789602838221547,34535655966783267246828,34535655962384952005357,31584104822205959607022,29517817271173190390511,31584104809011551474416,29517817253581004346097,31584104822205691007731,26861305980577678693108,309522645737445879256584949,33945288085635041661686,406215605132538870822867703,340930363831959589640278776,336094069753274360757031673,336094070185633119124132602,319167042135229309839872763,442485446314837330271343356,423142632894712303955415805,308303831273901293110203134,253902021312832249476518655,324003336069786156507730688,3109856503562975099229216084738,67796956609947007405797159546214552323,696981374102595161235098419262847787504388,493256788495342665231176453,493257378863210619048628998,483583611051007752809288455,4159626034822479776645955523336,4278468278593876283036271448841,4120007120223468589941995541258,4278468280955347790035913347851,4278468282136083506145896502028,3961560468077506571460467692301,4090253029095270880087980479247,4090272371908672979719595070225,4090296556919147956344774660883,4090301396164705704361229619989,4209114615680069486109910995735,4209138803052015969734732485401,115167761178,115168219931,4248692427096181505826641580829,4248709354123799555275068379935,4129886453165805148516367045409,4129915476241102157048018440995,113023030052,104430539557,475112864947218479671546663,475123491568991181428036393,475123491785212348228244267,106577564460,106578023213,106579530542,484794898125908214825685808,108727407409,489630601404366731524510515,109799248692,109798921013,109798986550,766333278270649176434343222811181160505106735370769207,766333278270649176434343222811179979913486017959465784,766333278270649176434343222811177913878149762489684793,766333278270649176434343222819643788816361729270125370,766333278270649176434343222811176880752247902696739643,766333278270649176434343222811179094469770479900988220,766333278270649176434343222811179389617675659253814077,766333278270649176434343222829315195373278762667774782,766333278270649176434343222811176880752247902696608575,766333278270649176434343222811178209026054941842510656,766333278270649176434343222811176880752305083744424769,766333278270649176434343222811176880752250108163035970,6277802215593158096913594293809651725241432499918587466564,766340586224883411332259619645679051158185935262094149,6277802215593158053350139681269182768673818615236379808582,6277802215593158053350140006045242462381739882123073852231,766333278270649176434343222811176880752342467139769160,6277820178179299353985400068085879145821119736517978133321,766338393972427414977882314118429976733656451363279690,6277856096043538398255517841844327981192682875902378283851,6277802215593158053350139681427653600812182665977591141196,6277802215593158053350139681269192440080375532269777720141,30255578934535570723662,34682797512225863111503,4863988760683451218,4863953572553266005,4863988756925354840,93546096573939651401799668779715834831063693038427,93546096573939650103705632598270526238491128271710,93546096573939651401779847231977433371115210576737,499313224086035353103995747,6277772272711382010133441783404283565454541512641308693351,166173459780896683451945461498086232936,766331816768990064801486087508153374029310836310184812,6277772279654005447405741284461023629970833939398050878318,2060145022143449308805405610863,3819512132756706161,2525695107773648276458404778866,2416739461273719756116578145139,37487134913011061199732,6277802215592533572590896561778420523721979492922515428213,3451258266460962938373844899087304677216689028990555381343415855223670,6277823172431001875801150864497182437182132811462993679224,167502525477800362327216208234809529211,421296175105151900869938689972827283098774814351705609656926638973,295011698492852656843920255,302267467019820483630142337,664272391165903886098524722651838063973251,287752387290192760381084548,2476164203885642158507327034247,2525624985795799388758018593674,2476167837747515523384649094027,264782796933714012697236365,308303831273901288814613390,34978161647371867460495,411048357058066173695497105,208709403989753979929430320979849417618,166173297343346817027320409715485774739,297428516934256593191146389,3763492480381300689674970960790,277154422952952319775224271699651990425,2535592580064181918812093322138,309522645611320888086336411,309522645611320888891642780,277153449070441320806481346283101098911,91546620832,77103986340849304360926145442464535457,77103986340849304360908126644834800546,28272802101705035978514547094680893389468035546364088775331420535291548581,2069153403604909313644324564816465576989606,279811905220486822755186768686405522344,4209121870120412875024507343785,83084944444126711705341313534976758701,30845766654107052020654,28485213877015359722418,28883389355890008650011861386040244,680643163324250194075370870743721303118774,25151356591633120091309052928168912,13785339665586851037605380519769707298431018932510598090526559371180938002866961180372777304265699,24015403004543045831202720606360548,277153449228916991009379161167478526950,28484961778804815500264,24339961177118137820708011818652651,3109856503120181183861853426671,24989077562165678022353925388538864,10385831797359241744817104956593138,309520579431788082558931955,766329624471970698979738651289271538965634746829149172,23041728506159402222755218484007925,5174273840196140618334971227265175119138001910,82955899895,3060299007143878265346250642424,61149356139072222536005628373580256249,71783180105351551290357731702549910523,82955768828,33649959783549092664318,766333278270665509987955427857427402486263460244919295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1739001867503331977212676482308753529475994980032151596268994976520001140592796859688058663083398874491453764917719475598565786877420788608320904674483943677860947194477798351537681002505287759772458630032213229686365952666596837609698211155154278072522427928393510705198045699019782214358278781981369267717794888161893611784195806005253090688166156993789703794787246810178044523866126685045900992842269607864984644671905162911513951766102010418299863009006774958474886791177463847418973136711026852557663261507790590240928140667759899434922236803282260408275953748207961410822429554055182627120993133122997310297092817257109014357132727518479177584343939722749491710125646321254202334677955054738872899256698750569395902456433222623554038281693467211152771903618655330718424059283068551251618703898665172440244010480878198918023004901278825131720948723903487931223205531869962044101543307397248283594894825473404232071548441304062777644168074939159589854326523616699104218027792186380778497548453899764255559952232305677993861889022322362997666038280467464290916505261261851642001750097989374550967555134979140469993242006892477856817577063385601449077836938484424532840790785645055334481450409281149507574486230886179343312699172738821641096473340528216925272849290192709391687744037678975864469060908724275897663517724084177982998776439335771441289469975881652442606477549952976440332732175328665116017545687615020795708770148569622050493082443283554922662906229861660814467041403541604808624137392022450864549276925070583994824718894477438870785380670963885303268372669541582589934581725592975984521309707932435699824626887287557751459216888410553215954506204235687039577932314638988092036498025798654484557969590719231720195538886826510005362519570237664468895471598143819654558797784320261653813405514278983925649732314164439385608032685985547258324315301936328918020152645112045704613348245054915148171008892672271373353501909206327453614906936787366607157883876490802827326527389086150291438371679506995755148862359277899220392309556643068935119659233046506470323484285909636298951099310674467669082221819552788787497302026536873063041615704833298325728776121419803464506342991715423806234340621353594943104169588676073142002669391872665646904497742686229636162562945108382097653720270816019274890092954106835072901387206942572949784933976592652509936255864743315404569721013306280029692692451530469819927486819920666956144728349163729055966145129601725816413631725687590256547629607760826259013963405248328594713360931351993513380272013525619324778588913515787749147048991058323757915014620614978738497844395128116628179993275033142221086177071681422549780212725963032551231409506993974130893391906699307466503760748393007099405202989325128296853383708270597312634183562873734898917034230669135837993003975799981813855311436774250220618744156774788939270788823602420326083106509842143909496465586937697166402624218464977542175711392075027809708627754892657457794272936612634276916227462270305590332844102449200238566436063051630105810009017288767083529060610335612776627494801852297485263634286474396120273842041896120879560880177553582606394237167633160100951871655108879267708169803330850732457207183483393219206260979896579837240634421023770301759591628842365506219195425611330888244215048400257475309340219330302796814377545083547064287305265582849922367992831888255721431846101448919115259317673363366217905504377755718907121860762322782498001454930529952515440553271125754378050071104250992186352458526769650413475166251749686523134875291082064597725256733040239883889907663150494976279484350104962303003888554080433139910925676280764475177087670212980018302836982785705742904881386896787448326301984363596036906687872711379185698517223685897977721130865114350288608578295277192243601968994217183044575025399415276776312630094221944382907036990781689692361994441937849035844879420780441282286475662542999929264)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [766334374842924756987806712669797466815012169571013632,27585225980556892053241344731943937,37783490024808610927619,27451601799733551272964,309522350535433726526886917,95841588230,3060328028448395935792596390919,256317657991490438823842825,27599608148458812937227,3050424501049698372588841571341,22717170333585195676965467746669582,304682955637978972663485455,51428197159745504179291517462798858869815247213105043643208721,287759176754973586400646162,4107742508908418067,37045314008291889779733,766334374396828171292239268866233602652808695696495638,295012731672674566862410775,696981374102783328121069797064632454517788,3451274722712230142074925333057520929453892619557706373297874435740701,3050356800613450062417428780062,307094757591989314265682976,51427510458053468660871743889439133690976275229906951568528420,36455018197933184128038,421297581519261537931482265472843601095816762233848170544364426281,277154422952952319775224271699652514860,35126023839124121130031,32764840562511371801649,309522645611320887280112690,6277823172430778835665442091393208892502939156763091309623,309522645467170511610942520,309522645467163914541175865,13955308070362652726132898336478273,3109856503562993133419739550786,10225193418219527299371861103900852836386578946086748230742,28042438110221288936536,3451292826677520933017243735841288694659267685677143422177719268316252,27156489905753658496095,680641837260320210849177688211651086849122,227305653569584767202825319,3451284597949432672167421751869794014220351423692131981752922056594539,6277811196886362546246930330399689615279876223595182986348,2535609511666448367960056042605,4248723863004630468084084708462,680641835962245996215470781043838336504945,309522645683378489909810292,696981373615926269470915442552304879703160,337305357765055501694080121,67797605706495997293460516603259196538,37192905966481298560124,766329623847435487247157803828343191254363203693352061,2337464144601255746696218023038,6277865076971099660530369124368132245057568893429957432453,2357271185524969736273956115590,251482546378121308857996423,2416720116099134423836301366408,6277823167680229415765454688747198139757675901932379477129,2535592586705766442870347633802,24015403004543931401038843736167563,362693684952231313743910029,290175255524937218701300878,24339961226686310250395827815453839,2357324384901914691888170341520,123626479682905264308842688850356737170,3060338901991577922423774581907,3050424501049752422387882267796,696981373615817302942164531988236096935062,290175846667452899757823128,19311171596153290128352630305920156,3060338901548675894280029443229,301058541308287839143498911,20284846164662158320711406885377184,766340585778863064838429711861069147884168277323060386,421299188653489174683796398253934292677525940146053835519641425065,34093618750726335108267,220049882736481432115582124,51428123608940470177888595766208674171038275116396646386013359,4143813095423579312,3050424501049698372593137063090,24988522910625383073479552463049907,309522645611314290210870452,766329624471954363432284452565651487628767431534482613,3050424501049698372587767829688,18243686561005654557808087485114705637470835901,10142373488557809100456557798528191,24989077562165678022353925388408000,309521760167550372834743490,304682366206947704148235460,73112408130840983329384587631895942342,304682365954746121257391304,188758245887610907264672341348112569547,73112570400034631188710815706995168461,6277847119135507948604395420866728945561322063023404127439,25556767106472755577960190534161616,31288920883831541241042,20365421138231644363140675460994261,6277862084547166471111759311855285215674743307474851239126,23203690676168195185877944975693016,51428270734498338634436829169438352396200613261460248799909086,4129890079943263992403891164383,2535609513438380730910772794592,51428270746470229296649253978165158083912729496417821510243554,6277847120962206589292478036996943368422688081822729802985,3070240004454149668973682398442,24989166711981803550128392893142253,24339485793635942417321298967958766,24339485792427016597706669793252591,309520579431856254428026097,308304569161698432016258291,15416493386689754228425211498796278,231611788816937753890343795236589465827231414679486529871263381004023470396666,20284568800803837126079475362960637,6277820180006622497234059669286418056112950077543867651326,224882634734066326877934847,295009779797257610433041665,577178715886279451109385750502753301632259,83086161844304760256977487909752542472,309522645683402684265075977,3050435381382074904257051628822,3050435381382074908655903446295,1393924860663822903262820423200693640762677,305893801954896804196717879,309522350535497504375313720,766340585778863060184427895237001176407834857892123961,51428221706615113840525666594950083905134586238592686358435132,6277772272711381944795239569467107836998414947295867868478,309522350373323924439930177,2535609513438380704522493203778,2416735833167915194939288622403,309522645521213711166444868,3050406367162404153156858975558,3050387024349290319090063021383,411063852395152285389952328,3050387024349290319090063152458,11151712112846314364934975364545932863846323533,262368634679266714182948174,23041778062448813709110373809427791,23041728506159402168703226862933329,2436557382677474330519436203346,3819512132757787987,479958309151519384916858197,544511608499847795289598624654777477371224,302264220284781517201020249,2535609513438380704521687897434,33507709348337608305975320458007899,10225109599637741990550980380364518357369782053277582628202,238184952586128548187149675,51428221667698613617223832684590289851964647694623157118735725,6277862089296957562233812348199534924571054011723023291759,3377203194720630711663431947632,31288416254140858668401,362686601186334227162305907,302267762492004611255801204,2387033729982914386746694342008,6277862084181568048882530405337941697379689652441739859321,4413800345921787262,3351078359224915328,231610684200462044767262200625915261715851019561773884135522425898143398663554,3070232750013770233668269217156,3451282953449309708338595712779445181371251842008627724630568270206344,3070191646535903336276329207178,170161387176995477069626962895728022926,3070166259093691409269766526351,295010370201167567222085008,204716203187042648315792186195337057682,299840464462251827968775572,166172485720110228386743467371007907223,3050435380791761079494198990232,51428123608937181799313497573745913992578533602445002179253659,309521760131528181208061340,284125314881608709078586781,24014927624686742370886763183379871,34805427028982903952681496392340896,67797524626382444011397843746247808418,3367337155682124784364033807780,6277862084912452623014524527576138632776992546454103823782,6277859091757099369325348046429580676762269269101198087592,3070196483124643542324197758380,6277823169507775522892011159870441883214427447600561952181,2971226561680780267947893593526,24989077542822274594695097619355064,27585225986602111447124855753577914,307094018911426702231246267,307094018911426702230721980,307088411101201899805119933,34388009943404070901182,33507511276721658901699567054591423,2386999878141017369512365135296,33832128924828120125821589575046593,256314707251099346485908930,33060384707474399073732,2535609513438380711118757664197,24988770503469386293974805406062023,3451282953047452612598548248327095921667611898728027200208647840765384,58491062406781639478676247560183125451,51428270719526714478825851396267347325988069025502327768782284,2525689059306924797475139556813,3109856503120181183866148918734,8337122987065711436386981301919025555720156362678714111442,233348511491954676949620180,12489468219446551586240681779738439122672031195,411053226980487224038823390,76513318367,24339961177119318538453712347698658,22717170333585490806856248589948387,2060165573882382757501375616484,251485055405562098671293925,205375867702510262222590531748359706090,22717170333583424771511195684869612,33507352825232333363208535753201133,555392667169343382335576779598782557099503,32616690140372225660401,35422018535405181605363,3050406367162404153155515979252,83084944741267384262372136243547477498,37635663597914204378620,25069612924076629232932020250252798,61149356139072222536005628373580420607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 59583827343494495647753507388885076128911796645504567060765158111885470893256133221922770748744473102498533561866500802424456699634139702287829982638310230005465350518715180097794864202392514765206697931797033795742885050325834591581697782376872049081875621600188423153852818610557801976200572393389749108043135071060946339241832170747991310150746729976894226128137919465690307992678832106181331700648920582320931497626946167204261482404114189807197271854687959732764795599606673970131487238655057186808568045363009722679335012922690124024624452711751262086437264081284991980549304773354891474928474755547453162594582707664102990028844414762463723367351175695357973238410964088591234178814630879138730983685760215088478460468731836059737999375792844764401248756748375748603610276707039163933664739068474171560001710745264846476711264980355285556549097577238309836341491410945535800393065717675882409030352556994127612713113109486320544904028776332369281104467650229134954115374058335620859532928279961268196529778265795701853001532107318235584219013406992769905397655687430551648488626268992501859421239665104287213211090970388480341682213810697852270310282924717833315912763776716046543756343904634705719132781632186506840066473928689269353722008620061134663191000396063307700754648883066920036023684246823327024873681791390416831590306456498948875261578707605087815182889436008769793227256309604170010923713395426064142313407644228640324574805638529380975120760085942999937629964291669738564134425959288476667756304650386233459492635217323000229948913965398212372917824767144091108174555641449592640203133964625926678285917896487049738469220910628692078303804173011258855274279813703920657051737601182049060812254679209310898205828920891204889764161833976966255262754471273271922816322453712982040809301242866183104702073334891953236194079088769264860592110919379533478315995637562455927529081153488625077828207404816229597438371987487559143281636139820288709199684587642696675323135632794454935123210017212244390814113181067158372570949956112091303169033623577145687534298645848809509562028314939138495052317341292915486404653422645887489865469757399732150166474866319521800862410223066930809454477202389456958295227752688163110933391570089839107961132187455782001572443241756926405548837255115590641398383801033574697045999856189798002174591882747795075838494964536741855681382417318592237909178978688097824994609743173196678274424896409602607422434711836483191635079459923834937483693256533575665189701474445754851608355465288246443559838024883289989705220021668700808485050187090244403339442727664324219218315842787155171194247332450945102968566003637987180180122940716532943138282078370314344408767643364356508125890238910652919097381979623661234442286631276615579768459239730111815320828630840466176001125497457059448667431113466854808669886571450050509711654632770039722375838571138754752544268749259329133032442270772348038086623153918025074484125203825841046550094364587874982511859734527053773449921227447521970158699523148240712783780520628130880594251967569596455590934275095776202324804766729557913156724597713304112683576065019416785355972822350480925601514254738117560231184255239015194166217283856293094162590730469898118805632539182009901865332324402349571955702003364411738927490310575867581252285786328545898043708757863919367027943323375982681507572250722886754847680532932290502424257183920128973128739034226658509897052033242965104441695955473674906322101038145101705844062856734648133248110459636125406320998370320993112809607521434519397331347528835411686316817378793157209108205629453357245969007449834126675288270313454378011832030674469348450533787894149300608)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [39881383658228796870685496806610441729,3060255484043646857000322864642,3060255481682175350000681489923,2535592580064181927614629713413,6277823172430778835665442091393208892503011359492664104454,37783526058003408852487,6277859090295240920071268638255631269454462637549934253576,308303831273890294772241929,379621155166037737070302730,287752830210208947914610187,372357417537512892522468876,309522645611327484350404109,309522645611279105838257678,459410703171527889005483537,372367600176287969400624661,308311652801468337530279447,6277847119135106475287167667442524384952858248291101349404,251485055405562098671162909,411053227052551430178739744,2971186666095715317053902722593,1267801730861713414372449490466,3109852876490368361153159927331,3525804362961725590651708675620,6277865077701850598978536403902357063583978534981640033829,1911606726310196707220949702186,3050424504739029172934121657901,3050387024349236258299932612142,4090256657200985369275139724848,8600633083084024112648552952436273,23122858178429835316226752189699634,33831970449157917228006705197618739,10142205132339686487468421257008692,33832327020622881016240913838642741,23041778062452503310179474363815478,15091123008167146522075523541243447,25070296340730316931745904729921083,10142205168611741242949953351456316,252582202588480234453816423091140695613,83086161774936595842370646887915394622,85080734004719403193737504735049455167,83083646350101410149633312073175144000,85080734083962073113039159651401111105,57163132643667681455728475384666265154,70456386216586847059251190246918002243,500954137036049498684588010755249750545988,1248192555934793988723529972610682611881254232887858757,1248182324174529051580930222212465619796093981994128966,1017711554404873293105251045721857102048736365873600071,305890702577699229794440776,28042438110216990332489,6277859090295240920071268638255631273734215496378581161556,28272842538332621273810881108715440419653780235595782365749618219034777173,3451291179766721141664120505557224992712067277081540111925477026731608,372373504827760416759912026,421299992220591012581586271638855811139982080512694323342149064284,2535607095586705494857716995677,32174472685761461982816,15416364608281867153874666606073441,6277787250912785676294648729685887763922674878218696037986,204719610611981313057817560680578192995,51428221703620862361043976582824144477840764836977215376627300,309521759915322405422929509,430393531643407235837728359,19797890041790804217986280237176426,421296577084868238466756300177709627189238054293800298539461285484,3070233967941727076852239111789,2416740668871193653455987447406,3451274722712230145069177436960073841981139866660193795414690278315633,2525695107773648283055474546290,51428221658717320546584407745961681707423529863597827166213748,37340209683300512241270,2535609505025620470633995998839,37783489987422799664762,22717170333585490824875045145548411,421297380308631209180920221355596960190587738146412208720467367550,421300393734362845010452144430186091762592115256943844151444543110,23041778062448813961316353404704391,3050356800170584100455439963784,61151628056158386069895997406646703753,170161711735163216163064005906252863115,64474454409112587928727811650118030989,2535609505025620475032310945423,83084619905766012650048404194295682708,12489468219446551586240669383094060631120582293,12489468219446551497001388614736044697053468310,24988770498633535441563695809599128,1238011374025863440584814302876,309522350535486500937537182,24339485790008722218605243905119903,309522645737445878182712993,421299188408250972741156921963934759764756800702689576116336629410,160191284663678515975019082395018630820,631635859755516942799583328910709858899621,6277823172430778835665442091393208892502939249122068043431,309522645737434879845340840,20771713137710154799146068446353067,32322569069099636364972,275666374063410497268651693,275668145167014355499390638,20203696714369596246749858442811057,291385954105731089848112820,309522645665377289028507317,2535609513290770771524779251382,423142632894712304760723127,51428246193615405322641217890074925513245287182167568311817912,421297581519249562386396931915651247997275892330810442739130209977,2535609513438434796092506740411,36541644760454203884309822994275114602099519559372,22717170354137377494408116401018573,3050424501049698372592063321807,20122061929921252018739046788339409,2535534550886916610472092866258,2535607095586705494845100037843,231611788709061763308578375507537864829406495199002621710194983177662183151317,421300393955117050414812274766967388628408422596064740086045906652,85080734143383198392956350007671035616,279811905220486822755186775288039216867,61151384419650298246720488980674385640,2337496788550188630651542083308,296215310965552139463989013,2535609512109170225729085282083,309522350535453511024809765,51428123576011376787316709819757713974073417671579748916959037,25150801994495520186889505767987006,2535609512110035015828619401048,309521760167611957567559514,309522645521213707139389275,309522350535468915193943916,309522645665370679878850422,51428270746471325958127804026664079828999988996185878122370957,20771713134087657849712969605027781,286548479795708716500522981,2535609505025620501427033479142,2535609513881156653861535979495,421300394028676836376374939968168045931623263409764217950858811368,766329623133746296707516723465342091565494095497762794,94767847403,51428221679674158033513251196351283371241870757683868375881709,6277859095410273534370470213182024167840782896785802565615,51428221628774438993575882240183169991710110078436405584762870,3050406366572054293003138373624,186764728412490822348797029350302685178,3367314186239072009213235206139,4090275999424091667344141686781,186099789826681371665669014852393801726,3050406367162404153156858845183]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 40638500958851453736158884914038482029250766989896226057721337639389175277034126278146112411741908454437312965888832364008027004272151776147435202501805375696112433089330401217031155120555705815716309473671917241968896028563522130493170736301693365095586600104912638246236223077256092256356566041822425063469823514427738568328429405617579790938429671129502879073056872926372101881390606146809063619544628307504612019406774784772936483352757107328115665447377258343390719254130835040162697714396018990370479129892671091430122235950884934316366084066798455157135432693908537761025463578558210427190144516576927248601188268449747667436123605438160106605288335174937296544763097872281473364641629002882252588923283560517133966583782585223940759751171718798655091543307617674965172603418776481149653341665364555806444967828801666513442047101834888769933798804318409956713585103557188726142801253421601825333305795307550648265655982327966873262334806660214002133506498987033721130112352310482298259966948774222600067155738243989627476731011313364337929128587894343292456011307562138838038530214238007848361285289903381675603764025348256294030166590851821030735423363397190876216923063997180797405015766440460043058244567791688797772268842587444019843738717965966731495769676923638720146791539818754532783642510867879131980174994054478439307500446068898948394459654444866727588303744396447176634322107705895760229364754917634840531277053741960544573725335663080321014211946164529624420586712517809855360808544661723906558106870900684735957963432498010049517081462191070961091646588103534928061251478641700920644065404690074569289227821221956435436416687062008631672608329890206130961610466065644605538256909904066699275416989590651462891492502129731118434736047987824628001219332546644907502136718933033126837771137096871533687043876217766072555774032633017267561459120604101929655267478527246142216758434010547908218226927437790527293537107036253881041965814254725245396534419665610834720208467370334540743125922537725578770994924326010649584210080277608278402262878846394803770903985600663141302938766501583606315381513600934195270140658745455739916606264995798701171877300489638710070256232607547018431466500508932574945706420283206392298152093293808985293035045384119908096652331113223885864531993554873084064226122752480001090504674441135115620132498700590921997078659572782626860508669142833220087623775609014137206585176389852947594251626538926953055455513273831284658932202084908362144376680005706370383843195623961379933719477796325486880288248914536098681833889681464463333770507833450310442471662567339291455401076233143215077369210347257433853887812216919030731072054979565036544662412359177220344037069949625283106674822143355461943126314314688691848401806702115924133535210230314247161650730866324754094159594239956095174011087622943024439848539024804781398793347763856697715061971763875287870048222638506650032960625727693113224794472387464756920820846870737621928217341274212619929693252145743102513498930017614137495419132771644425581565152945584307555405084419557003402902694508739179361827274859220660732216648538497745943060213571353533370402687321659422245409835494169309683709587287248137973666945965420513863031322191554581689407020508489306557910993158010935430288588437407157937626680555182679434418857393807486190430869038599606779607086011237476886354884129409370695188091683651503650270434225209198705862426023409070367442322)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [275661946304400851691804672,3050406367162458202950262364162,3109815400085126236027799640073,3050387024349236269293706844171,4558194811560859661,45749042318667342387215,2773169452988929417928004311062,24015403058946036005546125238114330,34683914569881133914139,19148912316906225125729595191334945,295010370147117773816502307,35445518505226789173772000868450691403577003546684,421300394028676830895743908869633359361790822812932982997359958078,284459821729836256161151891792464779329,19797969284462789789188843414657110,6277862089296823730538037563143739186348685337477084256348,6277859094314593430185232434242595742505707307557320562781,162184315182736186896179137331231529054,421300393930573172499002684197368763518653001894686482958222530655,231612340970130409795252534685909882292769849449639283939818942881122074138721,4326807392415580442644604932015916781889427554,22555000228333510446151441266055267,2060165574029938664904874793060,28042221911050895464550,51428221676679906554047897396293530623866939197443885126031463,1393961414839543386097941599321532872497257,51428270755450792017888871556107519441208831868951927666415722,22717170368644487329777069427562621,3774813833594152790104764050764134796186353989218730621344507079825556,2822606057120726298712267987123,3451289533458449506252401485865881747461859550849124369775984808728759,1897340247535481102550919217538112625431859297695728896854239542269268928980195512,1897340247535481102550919217538112625431815737563699825523120298055321059558824121,5298050814260773096660493411390353487539007811456487914214258538322106,5244130920926471817071159381216314226191733522611406769252051317823675,5405890600929375655839161471738432010233556389146650204138672979318972,5500250414264402895120496024543000717591811340446058470843573322291389,5338490734261499056352493934020882933549988473910815035956951660796094,5405890600929375655839161471738432010234081334967166467159710686419135,5459810494263676935428495501912471271581355623812247612121917906917568,5244130920926471817071159381216314226192258468431923032273089024923841,5298050814260773096660493411390353487539532757277004177235296245422274,5513730387597978215017829532086510532928104966836812494063087420315843,1699015332611594980884369363827558352568909995027507663205201814628116894104289079125185075397,1897340247535481102550919217538112625610287037355781340601845371152114610214148294,3031252380863288891603649286386700235436515304767106199994867556778885486120999112,207399332594188840439986494607454362540517022413696554149981793730510694796148011970992329,231608916935483533026235256047132888759544908595058579711178961323765069387978,1897340247535481102550919217538112625610352379546409679510797512321703318024034507,1385311792256084123599028727809221901130007275382203089063406490190546815827055992641700370636,15543011307810661192097130230194842219704668563192275065794955102535952336090269161678,1897340247535481102550919217538112625431815726265099483223799470117860912828553423,231608916935483533026235256047132888759544907215834905114831642977442958973137,183777976978065778931407058,421296175105065086209306132935499177385515185917781266737209546963,411048357058066157857315029,3367337155829698736953710188759,1897340247535481102550919217538112625431859297694187314873655025241419601728968921,61151384419650298246720495578549459163,1916702915783829464412121803398435084114142,3060305056791571720208559118559,152372072667166681475007561504027795311918779603171,631625222361400860412625312357990850500836,5174273821584839267129660755574919706605918437,25069929847608789446143348895848679,51427927407600852570676643362756718422547007228484752384104680,3572614227563132149801804445821097124426755514234407538444665189472489,1709784646780773366659653855012436197447914,664292329748109851069134687919590429300971,372361697218184384223156460,642511599809138600658772494793726065514733,31732093114755835893998,411052931922660649335396591,2535592586410618531096072558832,3367314185206000234111855007985,156867889680276666048048673754070784242,653316736766976852569559013862840911729282482946968879294807480564,573435903459913723484984381403059432332476748219599549231201497820015913597219120556881065907613411252497,64474454409112587928980013229250779412,3070215825937757376390993778966,274490611761449387114373338842778409242,31879288760580645820700,1385311792256084123599028727809221901228104949295694764959560944198907135785034669954007505183,274490611761449387114373297056504289570,309522645611279106643564835,421296576962268593370117468551377645901510155802839728102474422564,3451292822056396949521588759901658444725466503177727803583429511911722,3451292825271033170793981156593568928650985525292948218134685295745324,31436620943808122165550,631603954388920033909855359428586725710127,2535602251470738818253036755254,2075225851473662839512342325400422597023632294589340677947752225685865741540694369,1897368296122853625692138963508581453920504536577643787416988153433675083094596031,1284139652481625723018846600955067855240252607295003077,275660765694750342608230855,374784271350003903954622920,308312833789489383155112393,28272788618438281876061007636615237647608174799122117208416695517258357194,5138010335721220099731723789835840297045426374749200298868416535159701539952631450380696335125887916578118093,127330230942420311258480659571198355627068388165278436763585455554122109044784616941984247,200389864576340832964761961913172309678281782465431941929972835021238647425031733085607440735234621279494334314788030145328519679]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 125675613984585055481932049809679337499154454675356085836417489557542628501161321724285188664287402968218214914447523915030212534051552093068825871687230334139844807141369146434007693567409241115828800524888330351052962389387494378285303660198947853327057626136365468309482901519407290872631312369734600700795626679528929905859695531928455727316220244592601454752796002147511765598345927559296663084826202512729420485699309101587119164341795063113576630676806852471656963806478431229278015676918614529114772646441723745601654693900213881150760746898321765232286627756160154873079552901617320996074572899115595640180955814474311127399299542969161039858735993241095069961070814593848682619332730986406052147024379992447876021443877069984642814028614180265131882063431051898790945720570085960747282450980960679606689230599609414610310428941644571459990804535696114068599589428421326896649879013899448029878086298698316035388230459641437807269206566137402751752629856792954086919168873546122362212750585657291407306294513861190508319265739337048143736877843561738331471304352107903529249289270741244318311493176701817231401227159192211696170263846297420290328840896265096937197487526722134692625862038896732106364472367259719982391766757219941121063384570453755426239297546554375079488019586815388973068445790576919484802394648078942366030150288360265005650369501418995232908007544811610472543677117298839708785974731935460939928708068434391721986371661639870285705525430689127166671986509655914158409441076346915293081124421683667370509465222314150188703507438013790129076547750475734779906896872848396910841362037727009451922098854290398488360068112985486049214916756080265614992534650273323302736369415525815606037592229994494338212681006993170424936556425195391072957150062763302806166270780551571585500167013848845356472165981833286069958750642437830900695836910217225997154443969307611580126667086342961158218221489352168676024000790856807482825355620562885150240374592846732086774335553367497579389468169305399214391651122265900926501117155826928408568207584461187516892455306896234266536625417498269720340016446206721339778998428606185855341759782052525059887787655182508046888004547876607953550024163350749365009455228293008995790021594281886004119962353248210529228546042767120793444923222074603586443632177043591499857261479698079603690494005468388276447225993553088267874839283108745619800384609763639328174389299312892771629188715583623776311785303908660780655008988844505904728137584776420910681299541037306654690905275248490753035433646403329788533800787979092260526157236743552343866014301996592791353282233178902298112934845128986528679183963109060611727162620935736988852510064148722487970331898917269976660533608273425927697897693605123938850680420375563341136338888415159064748992088815410649205822038461609163406211353186955377827952138312408650863949647279411133809078445786942379281271075473980324902296446372395464419852950984131837028318607721955715697539507522888471303358116550953827784609035302999129114126312378603352965710169931063856657627522266834049913416051489546567762037046190639436654491910258038060605400638423413218035852633014572456347326)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26861197685253102410322,299836036667074845833730650,475120244689819433395427936,304671740017590956570483297,15543011307810661192097130230072218627537434429563694966569362840763581560473426008674,28272788618438281876061007636615237647608418485145388308592278118413015651,4129908215306604022099919116900,30830530399284500387288126004828776,421296577035843349128512704950130402392380937801176403850206026345,28558900523671824005078462306884205,4107749086650341999,270831410996936424983108208,309521760167611957566511729,275662536672268804435384946,275657519067782373536701046,15543241089980048176168797781663770779479482532616883207375603155474855069538474433149,207399332594188840439986494607856244210072020877381306543603737137221300441746984130517630,85080733895780679736624040538289248900,1254941489770677014077848203751022703355168351143041800013487373466960675220882704171469576839,10280480684201386099325732485128377985885539132565625302757152192089096457450809404386600970033802,28272707718851020802488140779258815190996886984764421248114834404463778444,162183666145628870042725544627421125262,1611646417787993512426667780920270888540817,51428123614923492773489721298663894530272791226976735002008221,25151356648452781277227803432655519,28272990826268621488522617915885535409282966643908303508514463128667200161,51427510544857166514605549865127726605604956824715246963694244,28485213949601381161638,170161792300235684367072180365832231592,24014927634359034425562530167954089,2535602251470702789456017791681,1043086268001597143041355131410985546375862567922873623565186252030579557109151958821992569614,10313855481637650319363154699287277237676206339833575147365370687761125287056250282139443825679156,28272896458224950478620186304675585726131113033723078470882202532854012728,83084619905761176503669781140747983685,231610242488669518884043265060291315855608370633764040347728417885715025533873,3451282952444850848993851051369979230612761490559470560354607983139762,1897368297116772519248929720898240494528378985274314946414754218309412789307743162,1897362868479098568044127553275434063328544229090472011287564429604858132748311484,1043079801767162265373639234787401847875426871183601395274580249537641799991892131743053683711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 861400931486131976475000009550599272259467049339330788540405146537915839868665797728445244713972424157555048531514445453520495188502487453642785761572427269301579960964876385094752258290690462243317008362223617471791132471429789958543561339465660695870227245604210918350554196018809464560983454195060344864898347564506018611732156339061716428873594389024150090452475568143074582778998538855283359463946927462984123748997268749666869574747911704883680670600572616802555128834841282394653925895583403107045463297359085186714112892106646286190112833810153931765960096438410728647908634001538461074283876606015410113273026105444625135233160108650549290671758517939634758547447165700178793331197711226474646077864958102860663322951562481072866677524110078214783991246854804149587030789098600472448303775612807464876334589166590296368593453196888213118596626292629835447067369904620740636417726360127781536217402837324363932281787910887653569064124075947236835043339735061636998238774856290451076618821940019716837974233346244944979130412217867891484202854658439087287688541723909827858557783277923156735678282514873558714268462878642643055980974770688198918565118441581704448573546901903211632316017683102641966514651562130090316070826782647777932351655704905465547109438878338532053370514317348119361042896868253985772914589694268030716068506339529630140485180807470089882585572484602516240449984189044536956820579906224431363797521857009721843050172236901303462318015041229197318344120620748905121874238302994361588075869772695788884584320788004825802125727235189858419099898927715455716296211503201271987034798297169849467197798310861824917662818922500328081688225671939054541081609734026906417495875926744501553247488242166321014420475395741992463814557166255103891625274856565156163303520501262468461646932173144828985350565891853887877149900235312206467960651752638221212636673245065557766181563378975076258286281727602769312539579556751539989904626271434255612927526645000385843620822489045856401529342096572674677825586834197847710729130310257907058645715790150320801564511519994347648065856839701127101348319463867783864706625965940005434351428062587473013770490844460558580938858611010838925860560415546978110928076519404556971435574667317766063365008131809772472842471704544825122340483394019846802899986422844498010256936417759032464729521810823300326360685833876343479535110974979211728062961748325694481231031649979981878349669223316400492296010060878797955455111744862381441103122709490066254491223274296501196042784043829858089652028614182059734803369258295984795126716968612681568965626639370012164691081699468984121645025004139872936513452468843590336897442802874799895687310244224111417836814830703559892977949355693221477892866113772230272291268219214996678333904811534459653443839000492890416987652306893104463183831250727944335409885492196738387898895899475833467081313408927989)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2134484966412746419627910914043116522511379,25317301342064067436521788892560576685799807236008460271426095920973833646537818971156,153191099825522096445049829559451013593160199114140844728208749432754923304233513940884501,51428123573018586809341665665409855588912933847028394395343896,3451289531047576561219492842339997671453861953073999782408651740716057,3451289534462785783914270408079608055175086177425501240890230330792986,3451289532052378717525784994766664916663342273642196750216041077840923,3451289533257582250720027701423136485919214225533848995553135704316956,766340221607699406051082750049553553781927241006881821,37340155633507915406366,309522645665370691153435679,372356974671531139325008928,6277865082452489259996200141126404970057922325002484358177,2535609513290716706329354673186,51427804804964427901625667547775591540711541240709742628609059,2812717047605735539791866272804,421298183924832781380514823847665263913713362481718121325464034341,3050387023611366495348329323558,51428270755453714485776866549536510933743644592443661902322727,15416433952269241792575318232865832,10142205125085246017967721440156713,10385831787685473950608843332295722,10142046668760217489257345684216875,370025925398350694775836094529626493583556337815129751992609853538686319402028,10142165514631209120506389058952237,34724099332255402363421858569460782,33507134947786305012361049418701871,8276074915343749669611879468178480,231608916935483533026235256047132888846662511925559974960162966948415478733873,10385831774387289934847916773252146,71786750255154611560057517348058438707,169105443390635268994022061500149157852782629731563537183410247697709230192516203616082996,6277865081356363031998022952473641345520710060260534950967,871576285513700948363704835129,4090226434055945436083524836411,421296175105139923132779311824721162040476323194440461559754824765,1238057313207405113260661677118,231608916935483533026235256047132888846657193147595151760717672717028581219392,528174731979813524756362019354216109382722,309522645611285702908025926,347239639440480535409945506148170223503041106924543055,3451292827079255438093122970462964135931983956484043960265130736786514,2535592580064181927614629715039,30830500685095894941928243243949178,307089591692840209402731646,270825063713431874027035832,28883300218163141336404689796865209,309522645611318701143825595,286550102550648480237821116,1267801731894731082500184087743,307094019379952797156547776,24990305696621218555133079032077507,3451291179967588421155257522767036781824684095124411415786451465313498,25070296340731054747410672606911789,421296175105098014938570442159365330749617271483836440841512983860,309522350535431527503633723,3109852884902137712962876284227,3451292827079255438091295647357840393706005238649242600278454686358864,309522645665322302977318227,64474454409112587928980013229250321787,766338759124829279101170467802397490914689549580803511,3451241805188112464999287694266210597312702313720794274920569808788931,307092838319819180570549700,299840463885652536126119365,22717259503954093552173531802115528,421300393955060173154521832248570023427922092090828306647534706121,2347385801311392010981060386250,51428270698574627496693644782946421165412403283865872112721360,3451281303524495701077466708867742102271292083695690829386086796402137,2535602251470702813645273603579,28272909918446002358561471120381411584306178468855548179841191277702847999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9246042410804281038318889280697978131463985167428388988548575815839609218504608184329079870944709094724779419928186182796746655675073110020775450472609105498516961626540372786391110078032567337031895811729503304411120143996660815737778182010681898025008576638864094671585208402056705762247567044005927783725361217137658827928751671343399405641010471752480500350064735047067959046221329495892490277043080682147231178622204710085826107024469220619715766921368430149329106649913684797793534630141640669381702353975183649172922092013585403773188194793938968340686971658222838981526442451257630614351682984284602359775518269132220115450753154530088647137769220899049409302716727412945810812670795142308890930152393843052478233371241892392368436640851395460419534720350321963096295853989265975540859949384173641216114977983107213785767917505193776586460437473679353240542167513759978478888356122316658572197774933555118589045310504128617324634987007747317480534141288603006009605154087930846021927899140980263125465020252596912385523349918320721431089345392986538114597899378033699370111580707514484442043586596966966885590498588655393806103400742151856216694023881615627697859829764507736462708304439284688337167634361087935214314244497533102966093098901588961118972150970846761474777249661803631716136703190674785600164964983711860881598484998925232011048378662731253581245882307422514631780199449400143947736868723861532092083375319106140190040217957658797683940389520810315611993133100457725979288037594591618460559663144618600302620130261410428476556440787269150246311924283857235267859171669925822434960767366522278750891364296308018737716452477547981653054512031264892411895261209198798141329047505068413589307385269833471032838065956007323874385688863517566693687664040089205240783022553318739252552731771342131899084156286234249779028311398905177482926361525686106675715450627970464711089323045491731294284840783867776163588669028694298934646145331149255754112447444513483755511157747690281705957266423493376904726523305554206605149498202994367063464283685926286571848786287927837673620479429008880460999330064492289564367594810641464602948571086292807029711715949722224958635835802581750132628934271947287181749525091821465208870425953082656160675407349168108479825428432609580885718498953705713195502369696151624911154150967749294905956793384604339421957978582574024414948883831817334938185967723632790740597675654691519015231736356823820080785478435352174205197119947982676023719659823291280714924160573367893826557668940187314563340946452322041157201325576394112908780312951311267011927579452093215437510833828505231590873899895702825873734576991436819674976351352878768836119567575699750829444950427606426485969635187622436882086730986548061477018999519721031468817055264456795574261201787330394632510845406222055398204427086831808639553600002115364652503981888213202169704112210113165516266523183004149225612877018306586593666487085601797577429017023336401023849099140415541352368110561889482054913390232523683863811895366531302913004941738906350093257448854703995372258494340799833915033807512100523253415872636284497002142603116475911315843728600516348052841351980470370512)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [421294165672377008426017482689834849777459497422620443731473374721,10142205128712466288752366194171394,1285060426521840917223159052494453521686024,766334374396877174611531875592939732585543504617184778,220050178064550389114773004,220049882916645209225076237,147561995675193791893482961208871525906,3525793483662492838916586085909,1633520197175838438906358083278916075560470,166173459780896683451999504693614681626,70455412472758985807693058785398693403,224887063646008479694757405,309521760131525973862293023,3367348036162021218834153348640,290169057184620314652614177,147559724025512351499067132704340123171,3367308141019678094922330578468,51428123608937181799204601234642715880164663479602420537794092,6277862078699108013643180043953501136649749302439127719473,379621155166037741365796405,15416493386689754300513593473179194,275656339322847180016229947,81756933848534357692519516704634183231,275661947133071982442356288,256317952580916272591183425,15416473547005324375427447540620874,2525695111463303382172450365003,2535609513438434789498658201164,270826244305052601908141645,147561914545556587245638548175702138450,15543011307810661192097130230072218623152929631909850155045603439987371766053293137492,1238062155109366094078000537173,275657519914494292149968470,2535592580064181918811824889431,1393924860663931845608775080515943437475416,127328348633584936485659690844751615008763669790872049600673805947816235982789112945057370,25070019022813980751505098938031707,421299992220591012581586260749155049984229667867141656299309014620,3109852876342722333381017640545,6277772272711381944795238839280552646172522422267969805922,34805575632566782554999779555319395,204721233600895253465997573148742950500,61149518437970387446862592061469236837,766335835898378377943171398983009622583283807687712362,28041933645486076698220,2069076316738061162920179743891668497997421,309522645340992756230626927,37783526007417282207345,15543085442792936682025162058668633069553818405840865509131402992019498064549658926707,180782877922809766273437100696511192692,309522350535479910310223477,4558181610442858103,421300394028676829067484058105366482933810860226554568308473896569,51428221688653258717837763411198373850856247511708185972874879,1688005245907568336105672261064098286018176,277149067753019218712570960580185464451,25476925075622780022012931720257159,14006555826428095419675884380261923514299489928,10385831787681637027841510403776147,421300393930573169209241157990574036228938095135942378414813388445,421300393734362847568392263756164772494239035559132278642034253527,2535602258554342583554009767874,25477222181232209360021626944200643,28272950358366003084506196612851660886427543794777230817405042295481212883,1393956762541538324597907714229881954672598,1393924860826250571373137995787466720452567,1897355630148224126506476717729904611171546176741408326473379767866393076012326907,11062411064259868499215532515597320948871503871]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 89448624414351446885254578879166136100796993673082067037322397952566566277443859858817661223054297547796138215853236573704860528685359264576649782820520716171627971447103729720506774705724637270192014772457048930735961320352258344882141153203049446541400691684223087102887580765459609074435363171230070520592922515043604067833775476300611858202105835472397258466307670559451260792728216051647817048857891059120463285542278722047470204258200190395785435404645838279862226792320755472874584298732668900165084898505305915872231822835485250745383407861525034026486081519106347482582600090958512158212011612648698374657895130326130814233531142875804140863736913847571312762007643804864880691477873189663192434053317346513135004837802695095717005738705288282241476402222661401747929017655684224593420120056369302667973155036909820829287048585135292501339950227481015629056883155768311930764797868115125190687687199166357798067340705827711557000740660330264055800600997702230954927555067409935770574709310038927578509409807539050941818140999821328261792462443367894898336194766043913396687842024468032999101315072225626665140566176224312870842080153315690419873278780193778241157519117205421665240301929928276027077250749948714921784264472540901755358935191500760191321605715459556450345461148781936579808930373173874625368028487609581576400970189809938322209949561054876478549103883121413589052374816840179135400196456253747863042693744729780926113093318561670496946966966088364552121987749191573928713724701004741301009313049068651344742302074056598919225946216575775442429513803748028002715399598454088638610069168881167627170681413398348797901232870350292082834673378917081558758400950872031813924956344749115407472115686023803687481431075906639864502815209601844695489529814548616513758784547917627096953287276818966652586078317796662240016918485003560335241964732264730974871843548557068231381545456483275973218696863238991809192418103709936269211585172324124645152776012575723430731245092163111645484119060833766378916110808358933188672240942438079709718821697925202946867036566357642448620948750503238528508654786917805326093519067913879292681022584021611096283123652680078519594506114236855240602827014305456793367836355627122522983814723997053562952993465731264244052264078296348312550412155160600576883685354911846413408723318520656925418722329671899901790312100996427092064182110613841150255000294755686269621022254586310349864037221480642694535212991021146006058442796185746097091747278730969596341847181302564059840301239998035237512682290427329343473765623818259003250904604460726517246398611922237153747438698909641569001891905989771206782153314587586824838383198184960172463536746402139273132583101229004867413086171784775216041793899844222213605526988740196846072486129352059213245592434568145051219700804237877488184014682282754078157285594574956393432269851360800879118968433323995636765857468254459625127609987172214134396336241616487504748055684748430885562363624086834067127732691307927031753593884015868841299974867636211957706723136188956417552942311190211088996027892135781)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [23041728506160583048569716004266006,3451292827280122693626592881024809904628543995081623742334062837014556,3109777922941906226372185759779,51428270755446406977590210705960885643538034404426549379899431,231612119831126724230932336673544656956150768990882890638548630313813408653367,3451241805188112453025934995138672449148719056172568604305282019795033,167502525319324692124102191981284434012,379619974628471217819820131,1350402616338675437877422097699664854392935,15543011307810661192097130230072218623152929631905861984280418204728570170138421239912,598938176717083698697919002282702714478697,51428270749463384649881165083163364559654021145797538192728171,206045106644333874438592155339918712940,309522645665370679878852717,3109856503562993133414639050863,2535609512110034963041860690032,3080108465919231488579311444085,680604615468953804501072456292040583094392,51428221706616209966753666101853668771919883857447357925728378,51428270755454080485775846882282857075898894537280928915300476,1254941489770677014077848419479961378269802011726176279616209410061231742951288397328657719423,22068053988432650514704654406197376,51427927428554767366563027881961076992601392896711697867120769,4192877697313369798442044583406053809145454726,27585225986601521151314490605478023,2535592580064145890014805926025,421300394028676836376374939964180199615667044377708109797656535179,4103816290599479792122311665905454913493278860,500954137036049502311660617508715479310478,2535592580064181927608186347663,20284727257128865654763462301917330,421300394028679829532174377343363298838700293891782224817505083540,421294165672377010252983770448540927475281312849719927087479824715,22717259503954093588206726867984716,309522645665328900048003407,421300393930573169210133220468945717813431132442528436349660209491,3070159005391055660314035691860,1897366487313076699007846525383450241634166930938484197937700290707892164868612437,33832327020622881016240913838121302,167502525477800362327216089487285264728,278652987300160196255182871138096821946136569447314014937608205405974702989660,51428221628774438993575878916301725668393166213025563451236718,2535592580064181927607917912485,28272734678792665928445656247845037662850745440688453662374589545873056251,50624139608420921717209309432833057150853054108526299724030463]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 33134433450084926515712685057126706589309293243454912063341377915353549799450794670081286513894671365528742990947309291352495820178798269865271910268073795175784073488259350623819565503811022829291323150453224545292345677565828102724589376194549529439326729495224084058691630236067067635122905239256373879523788489808571752452252798922276701163054931143852693772037275881161121305902891927553050434719997011092174713281497490529923158039686332000987251447161705387889648445791591918140263054747912004052210765954866713706570414313297749038180674047481493975577946488729302217963040639348081775986037808446054683005759950182783706952763403717401969479262062442602321413619591402822855542724113422596704294660808471169130158847492687104751999733473294025218555028856260705222689789829213066930378147761931551485316625290042216352871042270188949798765142433628655726669450273772390282567392804506733823396031123034851300294836122938580847593928219769157453210512228491284242197776018863585233865697373545566519779554184424908371689233799301523640310871313477290243525205020339520279912283616206603039835839471966092803750339126705918995444604032629262833060802214262750676931864071792797476315147027610562808083498577812712976741319331371943620957522538523019107892421360394938619220953805245600843187192158329597712078661140933055998994510648866180562405624802180305355540228381220397586826728386391574911756465367338607674930743571869662535082880255460910880603411459716925917776448111942861086744457808545604190908965043710998575597019678038514905502916408729856152302569032578567926760873076872672817407165510201990914469658284936542712204987108410296037759776829051356419471192681377937956220481880789206362329243766733516035228607565099044279276360863108098398761634900929326756713007403515620441926519034934266241376168397747906990441307189688148541806924460535766271671188832822962546787466562917922578776370909669029161206220789326663003996089670950544707138994429886572590990119536005173525910300041241889072090744343642921018176907372336886871381438974111230066580512594748569591987536754172062421666023614356297681225076828226518061513254670925408163076905644262878560268733030792895719473258207148583211829022996076129864285591628043269694239339478789192883344461255600945882071824021831174859266286390026056225157898560762342434195290364218741908815776728402519863190541989852978649488153094812895826006221929111439268392943019114558548751559997090175852403719646016691546264171031859183732679294834627399227359590296746157003833872183412741292326290867381121525253517727927958151407621986728404948694395855475016308356956488106969448420214908249087532248005015957163459496651844604680902493515656306505784539601793477692559077293270193490564518198496176558953255557522774825670503307862611013500406608889577622734402188514679702339584222754307116786518267490599488668763311259014217088690527604283635072890288869678945335438133038909)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28272990844371381281475363225211831743231981093141866936584849119721202524,58490819017866396543912746145714840459,9492781785312724356031474748302265,51427510458053834036379086576823600272598051585249507867010005,25070019017977687357384608017163223,528176726389724575761953505603520090121177,51428270755449695356274206566835969356533199807108995338904543,64472426158248702742460201314458149866,34156647478486546852604745595626475,1157175701578765761426513241963989854373997523979434503089729834512346521987042698428980700148,138255939232536870584416698647663748085,3050435389646198234879079261174,3451289532052378717525784994766661592619500037513069246905150797161463,3451289531047282307107677483686424321624532599454526711882493750125562,295010370147117773814408187,766336932381587086663706452045569724496950699231519742,3451241805188112453025935173593636692315969322117892344075281041892351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 502547508405264268301093396710185414460831188076100017737375197302793404508772659728015063130210002029611534458045584191616715626187869257526824865177871215067090870503714987525472744247377258041759557387037976696528413566945527615964446954906730611577432547630146334477211018609908659841323697344356921556719841177554771589945068512290335418703176448121378016025075726955243988477058394908465576351496435922925676499418988480543160382058240421898914685063755578784609420323102717603760003159617646205284575730628922664597000515018746556098463833664207831526513286826428083088745705844295590432235380788189197390635180083463618302670545482778918586405257772113634275611671236957758092482540554063951466470495740542671775259014607833730812641665028345145603750879514438783180353759452447701146354375550055438671879948756201421179560701785834027086794552384373488655615805912839883962359835079619762842875820380144786065268480488940790816997064038471947100359447366097751047363900473156536646162561982581386028898088846675333683082782720553098620629542085868645195247759201926574251281402367088496752385557486702988067201658924139779178050490838698180624375928975487555858559862147249441674826279413362587452875002548272960892886771161808513074533595881771304572346698489057446757363227715337246309572864243647451679449506717244111105073871428415103440491117019338213073135568617624567050635193973372692678464806276582400307790854439165378920442009981090118520939136522550458340966562780177234558829101792645574118086369169734027628169422466482333505828103359369249357349342760719911956638455712274739731119157668876302720914297324678022974631320773049867102998046827761526392374264882902576002597141407846402752674795276724109771058520590639198105188118184000679905165777274811469110388681856681697336483519949760007404302081664679800422736980169262594556088723859665011936944507231431657855026356540211795336468862154559314720662371191795741161628804339869757298851524605839381747478035270050015763009042248615781506588145458596051290320519018714282553074602410461165639671435654383119277162032934615570076518556535970749725119395901890830313908898194258842671675812365907779526045276152495184385323070631529767988957324367973181026145067893737276975789859596090603608896922019192601909754159561461610539565588800263770111859363619543798727937172864161278128713452761078161542365156406242084676534958922603378290907695667738332509597628548771415967746127930847662949194299481669164137901687997774686476713008232787754692955954957628292550986746519110814994290769672740160758790788230089016204683801381835914530063784859750091033073645729013946843087173262916902678687139794115798291446558012427605166812136327067942071753406409556092135577398139434232872588755159716075176425636261162375839760016759882244)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421294165672377008426017455461263726702724494161690503454160495616,421294165672377008426017455461263726435322190939476186280221385729,10385831774383895787981550281204827,51427510458053834036379083918367608702766305777628787014607981,479174069358306724394671279733439860450430,3050406367162404157555710796928,2535609513438434796097339106440,2535609513881156653866368345449,309522350517454505678579096,421297581175853815018941848639676957204403418777829131820439873012,304684285785520988619187701,290177175950145438522713590,28272734678792665879387839277087836547572378125110898850778788651013678583,28272734678792665879387839277087836542254168067756601652256427785809995256,28272721198819332353125760741303787366228810709368450265068635349001872889,28272734678792665879387839277087803875146943657664109168294114336061695482,217631442927400348351374843,34535439787401395217916,34535655960183509001725,231610242488669518883945179357903556997712922736782851992072660879356388615678,3451250038937906598162665764409709392168174867251755631240769507862015]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3290288858855029613912772096568942128109306141387740236867907221216563405544524055108908129714113904447118277554887726252803199348047920379233539016790032197470656014772287028281420260902836292911638070395597649597386662046534049355736570927966522057616831592646907329175088499998751568488283851284879218945717567709590858941647977742307617943146476089155159772324653080033200282306069261888321732593574940370342087827927701012127052862958336641857374864870447758070471691052020251945956077657440474704716098684890969111415573370381775551784693558724994135613137091443858548369586431222589665789716911209363083759429587954799998672456033930736314130902628941840913487013639035195894818192570961650747608278386791347534990188593143428250421870928698946387216050490024948597117200934919708723246867176415356308661565664461127843494676949429181129088740044208886200146276581211121030068732471777507173803754266228588396483726476867827819912584324325370889670184529246226611391548768295610193909001007421990339741175209289452400821899871994256607409299127316622179357712474137371535696365451825013556771405349305017578024644949700003328393390931011435495109104004868841110792660017209303590631353923893791678605181988651306649502169081749294941568889538289915568050889843650503324704227053249629870287635244966748759674500019065963753353242818410141761684447068931287682890549375908144101008141411429159729352465981095412517753649392756808993241553974279775573755016234451186007451026815813447512742898835957495531668723530367359017537557709558459952954322732754229289108580003840853209921343282967236844593327700159776790220857396315700112695318502474401359100566707397261377988824101995701311513064267790227929231148658757590099734769190667060347304157813795995420538317093633504458040534169507796155124655279369378198552323421324602766915544620120906008139911529065031374336028838382015452269308033371718375394311654743591878662521163191838905492348306661259254402528583296707425073664480570305748830701184572909047417074635624182932542566075202888289092090110537630785381655045386612534254244651127496390738558640601086758273947349537645151686220137332462705245751561956164613610358426356743445899731751333320875224864222816295878780097500414634287728016547722665884564390595977341434192272886376572815799181029113930650500571103671858169948387115065312165815042346456082214671896937226986421594104866572842500175838310415353051190935322416364383516824416965857480608367037888384565976114658964748193778929125831069971218785213780092792746063857455479449837875851940231914763008151945486570822134520174864555424628523447758982676732286724606069596444295981029970644797787585985585070400895293179779644591052882480381116744726054495050491241243648312877057938107235563541648931382486208710704512789392146792406942358043679460557052181482672103832421020234726875649268748682963650775389398212323080196)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3451269787604751599745181777317969157556994576226530524610289678067200,421297581175853815018941848645658483185435540205427869439245592065,3451259911965250525400745660556126898178427237486928240427689130763778,421294165672377008426017504472558387016740256648650112937086592515,3451263202974365167811003004195842941588587537288546408328044424898052,3451263202974365167811003004195836958845661928948018115759438086186501,3451269787604628943231960794389206136653038340835836164628867877611014,3451269787604898719317104902648371558871601005908157923566019303876103,3451289531047576561219492842339994347410019716944872279097761460037128,3451241805188112467992443047530790803133626531220394133793188126565897,3451241805188112467992443047509007414738703329895246543689313839654410,3451241805188112453025935307414444095567637385106967554419121573504523,3451289534462785783914270408079604731131243941296373737579340050114060,3451241807598642137017353085102628665163833924123021892264625657783821,3451241807598642137017353085102626006058805246974422631084193055942158,3451289533257582250720027701423133161875371989404721492242245423638031,3451250038937906598162665764409714046332141797993264473568627607381520,166172485690399667443894345171471869458,15543137330317209006876587319284000340970137271447046241047988814013857141533646431763,45168479335202637537426068297735976879794496274321222921583926563653690907,290175845820747581702448669,28272734678792665879402805784783356843083841619849692763191356661724784158,28272761638739333030042600451798443857396467458916647318604868478141638175,37192905966481294403104,33647816052534278268450,3031252380863288891603649286458551311287503924274011887139400873235718925395469859,1699015332611594980884369687412744566711621672586256402198120004488040777199038794986101548580,11151712112846314364934975364545932863573763621,204716203186974939615402552992009070119,28272721198819332304082908451275829661505042763907235029907653015662143016,166172485720110228386743445378624300585,231610684200462044767262200625915261650514145521087765555840621255099591599658,231610794790187953777712388481753652577269146128782833679459826135286032541227,28272977346295086751675108325258296399039976656192554944653166532973471276,204719610057316475021718918139340957230,35422018535405177447983,3451269784992594458623674761501809132363244759011325506335516769822256,421300393734362845010452144430185037047568863439203578444262581809,160191284663678515975019053803954939442,3451276367010823737461167210247955130139468634677330383840443177543219,1897351107571878001585838087483083178639201285522217352858890716373629657185953333,231610242556120401215049867703850430724479484392601152746112780921744160368182,5351970707595074376249828512228855956167466229451233972533291249215031,3451269784992594458623674761501809132363244759011325506335516769822264,2069076316737595693837745466247297751230011,15416493386689754300491601089570365,25477222181232208531357077693965886,20284727257128865654763457466508863,167502525477800362327216087286110660160,51427510458053834036379083918367608702766306246029539762153025,309521760167550375250667074,421300393857001410626756127098130604581388165131880420495357552196,299844891104318197011883589,3119760032732722245079463241286,1897340247535481102555741061615651766911629869859103113947273868869468851909305927,15543011307810661192136630776755419274540071893876466734281720074354809409997279209032,15543011307810661192136630776755419274540071915666502972906258731712287958958059988553,4166363263471410778186896883968404042322554620121024508387097408332770762279806600133282854048246953165642628346118022733,45058051393653988516827112203939544472555278530825740743374909467165369934,43291204328875604187243814703196625956727794633950121785253303265872750159,42959920504229657125446946421807328735010141403285943230605502103130383953,44726767569008041455030243922550247250837625300161562188727108304423003730,45058051393653988516827112203939544472555278530830577037021235936607774291,43732916095070200269639639078382355585684665608173862818430031285638309460,42959920504229657125446946421807328735010141403290779524251828572572788309,43401632270424253207842770796993058363967012377509684263782230122895943254,1897340247535481102555741061615651766911629872517883663684845298536034925262546519,1897340247535481102555741061615651766911629859224143164370297049373625929861047896,1897340247535481102555741061615651766911629872518857358035004696499198509559227993,1385311792256084123599029051397700329909695539961969850322604095910138817201337434861455156827,15543011307810661192136630776755419276367305806933045110738255929943784650179752142428,231608916935483533026823860060504366078079817692376936780178847291208585094751,169105443390635268994022101000695841053429631342992119673300116042775728176392753331709537,1897340247535481102555741061615651766911629869859102925765879754548542600770791010,1897340247535481102555741061615651766911629869856587906975026947415973142953502307,1897340247535481102555741061615651766911629872515368417103353856336577853682787940,15543011307810661192136630776755419274540071828544910579134411807065254928252714231399,1897340247535481102555741061615651766911629859222763940695700702055279607750633064,421299992220579041788433074975321610967642382165893819741072434795,4090275999424091673941211457132,3109834742898240070094595466862,28272990846015881085563374801159026312705143056945734619292000476726208128,3451289531047282307109504450001415588943508496564255452479349966415564,231608916935483533026823860060504366078079814609153564160960798148372703520489,3451241809004712925743969576267187019948183820092490174335211967260425,274490611761449387114373332245171971853,15543011307810661192136630776829068857354841492130966358159855441505209943866393274130,158196793197129258601459497002615645971,2535592586410618531089360660244,2535609512109260299916360066839,15543241092695361060119090481298392659345797891381754667097809589749991241627561011057,3451281303524495701077466708840513531147949952435018437691802097985406,231612340943157294671386597277797469716660683720566240941357322955104858318723,15543011307810661192136630776829068857354841492126311788227805468025124936867350062983,421294165672377008426017455461263726702724494161690503454160496520,77103986340849304360926145442464704393,664272391165903889725302217531119676827530,24340129586531653062113214096353163,37783417921032668587921,8544860831795837335086489798373325155189459737889089173031797645065509288916005255919115163969436,3828773219036456563842826521044631148769647028292825158811857430652845,295012731564574978445977546,3451291182377872863941710343001266588769737330676634992507338460407772,309522350427393520863946717,42518208738035061043051122046621599106053270429067038491075100552807229406,3209061989064499293982232972721234341124893058270038593028984201405266650788046816,11329769546855264479953437451184275479807698915,7927202547565894244036403308239678020491397597268674435746836021615093789493447371112365894255205641372182507,38763658725380994342686614857542897259919867148147104198393104083967944684,1317120168004851554681465953124074546370215692338438326250677459866996775180257753523258735825213930563079267882509901415747803022403792230197247]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 841417926802489367064890947393589835921950339350857674249345345065503683535288717619749151623052859462736737540053750122298990422895314894486759732332989810484656646742336904328338624642396187940966444280108260882618476775714898273714165471630412104614589521190094496295218497228033651559759641016275323345625521865679692032107485528782990141312416679874087847165140339860702587939560578288737359720003755155670311583407442320762098514883666293289091683249756694531801099705220188535604044163252606800118528731793137160028083587566374751113875605710297347037931349251211635314903489740229794282484647578899428328508846743666268969962826426966149374694532961838668222875720380897489497973336985744178150009968448400003834617654878210390185558223275048742406664682629653377376630479672779427138280878769937756683704229561638622394551829141361515697794561296170855252124716096421944227148626373406102567642559376024681085533474716458529755876206331556650504415676391870118881191895125157478500221603055998966128013844297075602812682479849581538870233222923937683806703678937910660339831196678433791974888723394968826903246174473968202794199080125304891037236074679414147851257809363767635091038427582088353226773671693319970753734112684946262516412687046976200088829721911613561605398890098229323701131868851823505063583746974344622563471200480566365061031430288303924604208922102670119510263087278506218377672359064208322771028751488476991952323306299040880780026796409386159379847630334144538710818736607709080450033267296145699280522257319491686883194995348535380773604308502477874864949597259330348205124017022200509837630797039667007087223273676753043538162397185972417969723957282289585479507372465785995350064678740915978284609786792890466539530671547253186067774235031262885803352618816454892138660489502017892382299078938348590018558423037924498629472383564207010986378378575162878031923899452217506773338089527684089046678294216612314724922690911682656976869048524271777607498020837063985252317998479311470186124893150655947028140839063153530523755000137560731832680475007385815045261352245357680062596991066813666693658926230998351488866316713624706550816166282189064028624113555724735203452186566568127495992037451626877388644860410326592154967198462802937023022790639613135834130800916600527928071511214673316926602054347266218246329993381864044002199071971445307797719110025454402420708852324711763807450648450588080964195343934913319252759239670594252599408400744188634779490835274026706116372852947452480661603685413111398594175747023318303082692654239422848415101046064970846107398817521748037002552202946286908018514600543053206993882781324892677790023881240374573053293047455013617698372881325012279238390321573806579183356493819437002761486275604143421437145781712873241980655121922291288773063672038418730422246325868783714833205904234493344153454608698320040529008087752310048822342937026355999716410689714415805391321308602438414546711567354419235040496326090647372840742879917389582476327458582659799883192227150873816633189365356376320332401921641509455537067291714745581869584770297773807059159962201410925192630196243055387953876183191553509051945491429652555895497916651099036215354544784775431313295886018540041360001698934686803969298906233031668622106247431230594433111498149100518239894776731863489968778656255830)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451291176551839628313719638655606878975077205951763960635677830195250,231612230528667739551459318609800551872082472348181711429338934375084337309835,421294165672377008426017455461263726702724494161690503454160496782,224887061952652819706456210,208709404762301108406129317473093068950,28272977359459926679260899846929313462191988984280897075970179538340456605,11240936858418666293953748052032969633069508767,40530505790159378672269912358285815775747351045086803456834620045795436704,2535609513290716679941075216545,143572851384055723412567124454508996772,28272909946425806840546113848957986037768700428613995134429566253390538965,51428270743478170069601784906740617816513609674689874053998809,28272707718851020532753956887003597354367550564574476985405568744984324314,297431321127621364546644188,10616428886552806591494512167110823611964238046,3070215825937757376390993586400,2535592586705766436268445051106,105021344610109529284384611768929822995,15543196618580996433191393148758827867840658758343198661912421322840612912705701849375,64474454409112588224182001187087493408,15543011307810661192136630776829068857355064554046741510952230737296877824964295272741,766331816768990064801486087494853861847976608300706086,766331816768990064801486087494851795812640352830925095,766331816768990064801486087503317670750852319611365672,766331816768990064801486087494852386108450711536576809,766331816768990064801486087494853271552166249595054378,766331816768990064801486087494854452143786967006357803,6277790242971566610853774028757848880887722448345172289836,34683500108955326228781,34683752310534458976558,309522645737445873887750451,37783489987423336540468,6277859089929642443380245268792621613094028434828688271669,276876482852898336198142262,280504588657459513487665464,1897368296233119756549139417993863062280915950450944963453782921242171166994377017,51428221688648872830143451458605947840072904767357694191249722,231612119831126724230932336673544656923478344854489658482573052772122538977595,3070233959382329738054484142396,2812710998254018736017188759869,51428270755451888054913888939660516867330283632420608784902462,2971207224918288568648252926271,127329381009956765828241329519058006278919970066587103085601501705047619534882154386204992,9980015230933755707253020429003074,33831673308485212695278006945753411,7139992555891894109362149334493508,33507134947786305012396238086383941,1897340247535508072376841970322265187536488764655744219120617175630968696093976902,3774813821339754409153460856709442749087215889593966606206280789535048,1677063053378625584836737272306649453734217,156867727846904408840717657774124083531,3367314185648776187850554517837,766338757117223152782361646199694621348031172199459156,680641837260637130753822843051913214601557,93547211562161028175344414271512174780365220522327,3050356800170584100454366062937,3451241807598642143003662988804967248319826365938749881828150998903134,1897340247535481110783665877007821590999500045052104942713512259574731829809162686,51427682190353188719702845711768198856524769137735074373872064,421294165868551405260583714754330097767561996603590599384002111938,66505550734987755017365088399500889806681295071688,127328348789223979646906138588506036036124158656302634141780638901294048531068611646630399]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 101081261907897862806920003000856408614105741818261097303992574124971093243828576062598931771619037002398912778759029204156651810814780450634361799024610449834897320562508046587700058787978387299309549526576199233446046820646263860410780629945912065625004726705055998864452720258450784096007433309086189500938870183762544187801137687099858814252060370491993147604851627126104441682257385352578215265960300753603324101365818643522751992757478512292132375286236414681897753591761693849552632557825874751598142221199198786410945391394008292283130362247333826099185303296402335252805156348768956926204769334897026211499366834972685874746464751407439713037910228614073745105425640841131423778965069139377163290192007704757636503176464205855370869846885151677641893509915430328747229348515063853090036821131996452567340726520246661151914215270230455395597496826928456475616834139798229073266654255099240117448551707334289600454393507955675537029270665719268756368058519346256094201761446074198870096100096587517819560891680995441917497599542612994560627033059228772005139457916028782035584027326356728506402738771008375867968754934115540776228374515153976445740891868898546939057773063698366597008459921937254236036273423298197226922618857830256452329547071568824957169486037868918502660400751761485291105246381611568607758468376123109365939370276498227519150642882495306154201920400754216022301680223134547721156287940701015568675204822550186664090038326122835644858843726056802584663359042177888225278931878404797931116941501177231349408269136546974060011679342535205679303247392900103461574779476255803243320091605236357376456069382400501826643420789730967990719249560037982901059859201586497908734455899133335490778562634844236823976451158969516880632110676518409140154994058268384868092747416193397735893742936992962713636667312584865908857346154236632169348675864824370766161159982301875150434470094577008587007161007104744192966285687494379736803508927648730445908520548671332859311715584353268795689427552767173804086189823594034061789171500787712131824417962668497604602639820982029750884434898938077252462734402077648870799913302391600703006418706976916278167741512569855218500660120868634718077411972868827246041776432613729667960276705385286353984256547787193789435220238321340216000431474522222437990376239230500929848422453352589508261372563253408392413122713955755942152844408506877643859292578073309177586265628726568281921366222184051893040157470890264925125206412466897569743157429030326521091472506626213575779329924605647408010451463585957213377368335571894584988596082732208271144483995423661435297274350182622225137707115512716839635532401612946972197452171635409485122541315468765412153419833890279787201183591356666001820950218579876685968257755750136698084934187032120529086796892505878303689797887198603439996555480071297213160122978572279637413460430229741195395210927197482308191153041447313324808672419747122145071877347518819316163790280428345227747691327742977267059816877752638841201917839509782400569)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3451292827882797984077560311323679068475226923406440828406862476913249,93547211562161029392378130639611159832523335936610,7870416797987819178001300456385124,1897362866601243863624381001057601950994555923004694501153333299877945958948842191,10141789177232341332106342524824273,4326845520656268923980413987242305988397312728,231611678051909651321212965784199550488863249306036994904755809511637003447010,25069652552667210116034181551401712,83083646369913287367029703097401125634,10142274488417794773575698454850348,15543241087265839800844553102603003943697227648582260172421668975896459860263608167230,3070159005391055660314035792775,15543011307810661192136630776755419274540071915676473319016435847530789900902221130632,3451241805188112453025934995155006002193076061893186084020275720924041,309522350427382513131170698,2416720116099134441443790302091,15543011307810661192136630776755419274540071893885773683239543329014449660683909999501,499301269460948690666630030,309522645683327904588475279,1393966072005891289404197322801251133303699,166172485977607801334936724269398666133,15543011307810661192136630776829068857354841492134289428149317731187469461517094136726,74375069503454201266000162211797499747162950110122090128294455432737818828282580166088167268649544603,20284737160649179937807856760138653,299846663649124513536060318,33059303885329165888418,1524632498217169290331974388503337180474275,19311171596153290128352622249683878,11419337390776704127111054375274216567612386217,11419337386788614451940479583725704714811878315,309521759915348798266420143,309521760077478384851758000,3451251684442978873792322583486726388786870338998062454610273648946099,270826244305052593585826740,304684728399037254392523701,309520579377813059704204215,206050785818193509776291195886045440953,3451282953649760053238259112301673329451651542700222098012756050357180,3451291182377750171508797976361730426993492827815544708529913806629821,231608916935483533026823860060504366078079818828429611061190930159088333401023,28272963866321753176355210991750752889225613690394183119610719220748168132,2386991415660280067108142197701,1295948129870932411318430232417375739128775,23041778044314926414897535674624968,1677075682668208464557948565369922405444558,15543233679287551695302490451407660972985414067780958037818645769738103284673691954146,3451258266461306250303728033265148258323214039341067085254946185980899,304682366927719370751421413,127328348633584936485983279323180394697032269133205343186849031838344289775511939671043046,231611678132840507789876929629598476374774291211178364629428091730535939746791,231611678321588109442961723952631500997046821758681483570705188874423005785068,231612120100754170707411132803989799803025309075634561537479717534095245224942,309522350283216752083872751,28272963838343354127554344354724775656077332113844497686367237793563552757,28272802100057120621715295327741259217975673658684215490491648305676594167,28272963882774187328083874456031806975527013693039120301943090188378876920,28272909946427615406041519541169793112212171248654465146471844217717959674,309522645683363088961088507,5174301065441922004403806398920305781714234364,4639055955431405623320405216422988190795312125,127329866699415523332978410028459220812022023224068577406557112245518001522827970359503871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2511992839645692887644663100810036064327835297115013451861827422841838991291212852911277209289079842220986390833721133528044419544645125924669748529719948769502139979738596229249728380749239172293381927425849757663616505218436461601795435890993571169373546959683916496469450933799433135892699058269489771289797833389007831434450225246137315817417814280257928481936768333475959832190126569035617478587845811506985684086637087273712062805205298341039798417756661727755022898648961348544425673858692012496279259041009545571666521980202724577988033315393514567054080099364524204040472217639558732400521770014972354079501374314372128777861432538108137577892131104873792961813323384601610626783882951535529090265398174462030087693330702535184902491276122270633625133332020320259793905424261205071074642682034903435306682054862754882120898742979398401324212377455840633267826386381243670296910805521857355753887906829319789124464111201656049804567935924471314272648046483291031523589785388595838620031259375051411334966115561479166470178905873866009049815935259899428624833613301503087083924219410391774583117251777600290781478243139239325023073452036754949337451219935044644675330019637797101726689633767255946240593042078858068539465722253857555318864145735966372676622961448593358110917825034458597243091170169098349449769932604463392406678246697812015160727042371351665713657356979457809621885835580781336664405382865187123032096503647010036489659749801562230356053526669858677467261394856966038148585661587287942851442983754865270456615734486873738628268030142934121035212350820929422878445902563245869903951748663776964742862366236460097211376484926745720065882860069983060498596519707608384591394528475932049501681151018718722342609459406440610927135140555912385306771795372703546038311607947427812946600419534361465594035680178828699071730009363378349294206326878663018137558264383359419786387100043644972439325451367297345048631525824252470840651099430679361763531850998126482590781952400205290954051214807344421314498031955234726179272071506758405775043675618553373914223056827788654756653808366405991535266845247277547305800877066717751637585585530290019540808064805064035379041644696572953363536037705797674670205516666511046370940631721063792221411398468135848523000470754438692697449719703507447386169010914229107175531265016787602785449263194073482659628979533588450190034708956944378682034774027436499255387021391290495400933148951744695554956007472675599260365482231425698968093154126237313072228251439921586541469803223541644759000990658417820735740734273076304440502736900287872346565318161742806986059043071659547234395623118378086267530974712427357047341757271934163640169754885022828860020473863017768827021139298019505339443702519390401930289064599060546678231042143394719803690797685604163057179877777811849402288604806909908049446837922048996389556866077576904199561679456576786861202355522764754945622034248130418297290604643136237822776869460012772255851646472473544017709213326666922851278826964734072216681042914843679945588110625817296297567993)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309522645683385090199989268,3451241805188112453025934995138672449067589417757961922600693700242487,20284846164660239679069400882588728,25317301342064067436521793714355596403950775751266723903985614775713784790379851066433,24989731256167687981471745981426767,2525695108216388159634749992023,2832579700150223467455416314968,28272707718852025555637515568982534815926265163522763332723118409377557593,631603954632338665762346855135025428737114,1000326886483466784159179254878,1688005245907538624335508336326903075941471,2765619114906811050639287421062212106358598755,28272963866319141141825703182988121957429259797129475431254546810638445682,3451289531047895320291992947222532883591666981255064976835175649291380,3451289531047282307107677483686424323733962629036299770527605555211381,28272909928325257298565967981072341571416083698544501633211423044532087927,680645826161727554313640062963361338174584,15543159565112219595685840307472641880721971945119670538816245709802477090436925009020,2466271571725911845522662108286,3070233958939589835101693488256,4991226424297855522988632709849457606072460217810878300887541128190310483600102305867974859647102223477124256,1897367392491156212803872730775723628066631179288089726801311684854961545421958305,1897362869141571857528110629502588564656903023311349742219168422887801497561509028,127330230986873617354676430929438048576769883227533672404553616395748629337970013927025831,231611678173288656719533903729322037355921108151172651381063987807465495243944,25476925075623961496402958776446121,224887064042325242608331947,28272909928325257298506103046862601284863362505380110877661004895678803116,231612120100754170707362092946682091359557841970765751643603917882185369955502,231611678281120213253486981838151272362723677923637192649913710379810035772618,1238070616261937829774353149131,3909590726132739282,1897362869031346143553846255807368736237714156549906317210940028365063410974371027,15543085442794482875411379662136174901953764314294839931735005814664469297189846559962,206050947998215580402398544617941216497,1897362868479044648154610244784427704506156660555756344987332473504286331225681260,1043073832006327799693175024215493793358088346910289205692358110960001236778584396918744984947,168826073586708445055619835703957171593,127330170115407426944903059689993787664653061609380292809562353966381931520420193193864594,15543196618579450158879255389946963748416981971359165075785192224960413506725892500964,28272909946425807281919797587531145768399108976438528933761777352817159656,1181600620915052454101100709931010801577453,15543196618580333825102181053532486326573268712853546869223325186533252124237770960370,8544962709956185696948866403718998446187726518981164104246422025188249505474503616046766685597183]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 102563698063816155935426363103317539043447564498971163173447324617847206352556930463186284435603813607961030971009926737122340209422081372395971667115152027711303926193636145453986485897605672187093125976262310744187768101831071947870994240515136093119062165367053997735338280786208811990609400689556307608234191868392183237138042965662877151139279602584037734045099019053596521233842022070926128606001494102765589662699318539239419609316155446563267288217726464739602790071447513019127655859177473986860340989171621830196175431526230960778941134613400877596377199035972635732806725139932868888333755138428041694736675583341139565080797944462687733839603584358179928055778130683750733187758003667262055130341505423317903899915418186221747381644370800804732070198415596042779008936515807991050961522987830123373505979484364140195079003862986343609687050739875923210904221671532763732107453061382309883445060069354380287352897892861646927471111022486642156690223143831888340584857041508630023971132985150914900105018740068476752232720883863336789952161800367695516876966462772374207126674998727182295942261678865548035333455553439007880198494300652346892798660502777871927048048152243887550149587162634370698585087900529625097042356791238667729533174787852498550878044169461272773659747328019315337034784372049473509560759446249886796051064089367679723428617980183428976295439508784267846657648042753020053637278666079174908267945958061092318671008786706488285009251036795323033179168459778146883644825105046869931520255792606788052437745526008306580648124811856753378729676206187011506107628748551300297122421710713758954233710686382469254138762574022326081708335145315751655200147702225607865721488598393721319107681578736068275540454728016922804872144092093318545176038289106738808323347575544556208704700899197669731919763605547243866997513490457602138978230763872277738678691830592987194799244900540782319701520871358620237506042305201470983231920858873369750794965085738581805668693902316726635502603514324069877444003143607093549598357098742625280133045176577807170551247780343586655569666457654466462071106372672436860155381147109793570479078478803536381586415834674212024424728652890269491160832968723893169530443158339172120487814091399771963324592586722582450342965405670132898354795627973672407957529450045711112281115167474112395470240475960959733964698336672963563971291847186893344304845771392745867081933886329502541096843384224630732858227243678625525395538307077258708170370994436552687461386983508529686612795417908095234484745109320912494193661872955614802980824293902453224973757260393480796925967461703683645267246295620459967362869540193828524743564833835347204451925942453881169081362230786999155147526146466525039447990641998101658211164820330875420357029035763146652629385329406269687945643617495030530888654824345517888633095866307932443971951874803091623718508062986548295915730597277461817230818866100487979102183186723599084292230065409857762115952)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15543196623104787581033163265979180150239623820468842750670776546511277181658249211431,93546096737294462871489829307132597446382371909164,566269739940119659594507429348574212632113,170161630516378612798447040503408406147,24989077542822864908524257444408964,127328348633584936485983279323180394697032268954636015487235850849114598686697713616334469,692151124832875572561698693220077556219259770699851267897727924760702760910212578318713514928392467558052,25069929847609084576034129739132600,170161873905243075830731841512727293628,5263574805029619586935805599109574319678205630,64475022564176752030557602448761728705,421300393930573169209241163438415301699752844181793455738643721956,1524570024501010833868859918431609789492977,15543241082741717301778271374780526981907105181450072581392307593000174248795871031191,15543241082742821823884295541512647073254771313480387534660612358411642392438694129563,151550166658251634968401382553807138716,28272909925031836967516921451405987414942449123193003907010502252605386656,15543241089980489887966257566937051083015546159264757830020978555546095996424095182766,15543011307810661192136630776755419274540071915673150248927933518559699644971177095102,87698216571441294555004021119568972601137163415493,15543241067361755058520909320132772816429054061605561780990215700395822785107386609618,231611678348544765101488134875529647700030600309455811312888425360993773596629,127330230972060372889127692066629723885966464342839448329456181249851340031492038371225561,7870416797987228882221728076181466,1897340247535481102555741061624642194501323424332798972718848390534485767103229915,36750364279060676751324,26566338247969645965280,28272909944781307379635325914314058972879447822668674476166699459250401257,231611678267648470054463003431107052747146134783494550686610372119049456758769,35452243497927368003289148286973575964260429927681235851204246956647130995742588688033746185717066337101718130705669881999359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 701038130543904712025663225805935130450633663691962356446120310396404649241108085754725738081371661213239625911593733281280629025249941343204326593262635961070397951622095741347449854441869956211551404749282800991401992688050455655038732087512309179395103168456833953470101174937224762667856101695813297655139026742833047598882803426822864663849414443202087980124659177052144649626502721681351490233115486203269981505376066499049681969812217789667393593662096308967292226503849533194257327962572348895084121856692877429706484103523205357772585764465767682314437166481098368745646595508735392002536392378879205838201021946935297057598939313917282283212547111987165608667056957414902484574096825059482412584839122642909219500579907673800677988027995139370552586106562191080298015509062662477080349073133743086768974443610664672516115611648163315477378320245914942738409848690209229209578192679789141775875041105027156880379904613730586685345499982462607712850289028310918723387534541489623739514491664958988559688202776542501342994297434502689520793133352697696073723834448631010817695353950966449098490985610554774991963507126153365607267602606625512859891030992113581019580397852605520960693962725595119321747272556790549869967786800522151846827504305513468229543954062524926802569506567390425050302506495265468515969780591553391354754046664067720211297914664073390098834571167354910444664247544607857742900478851629503984010437385325489358689518710384312596755887541031260834787919192938059053285820942606575870374841621645712537306421471751836259611865182399814287629395035710646289384173611796435858484832396476862189973902662279897637423206283011010446763343292293859283987630783510206767068329510457424736432369527794357660058276080637730962795556197031255929178857828347782028248920130154028450708478128998499236976575909952201147982250765053632568494549242526145985720620757073334971244510581442821460948653252900144569037280966720192215634183212688706193603666280935046832555782190472178843262110673864000596404470379330116605274765205529776845457155308587245838652752992819609299658999546644567677019418219533662818651715505813275404230829554963692652929033279371168590205800145256282082919673188450787757226390062592722596826557223100730398178792085089428846462972427380058872546360859196798895751591136169795046788475550266638698349559728107768844492722766025260213022952868478161257825293307871515130449691103868961033779452320686947673378562025459007286122624454079807571950074415114393030800656452733960590995328880277664109312408820206352652149283174992470898101139342316856169223709401916994123701131594853282662186058087781734822441602027517781560910769157473101804791768068505725588938570279626518821500588586607023590911552003961465446965724525725930451628553465767656878367568755400801071708130790736677597271649935977528602793991971868336072683979123499536119430085274703310394530175030370425485935296)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15543011307810661192136630776755419274540071915673150248927929889420841360473068810252,1259015561723345986250385418716318883924519468254718949394697652983281770311511958934648565787,500954137036049498683407419134532070322210,372367600176287973696123211,3451282952243811935990640370399665401962823187898726959710983360000332,3451282952243689243557728003760129240430264713145620937568176084791761,39867938140867484548676175795507221332312044583753610053892691250868302310,33507709397909322960942432741175783,421300394028676829067484079886761360609671855514386802357178380783,15543196617674824219064974885117135927487349965126548624740721594580164400935768863222,4697656368543311782784887313687183280782399352513200412280706433093569112588363412189562294971530908927832575]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1425350707851928601856002611840551823219671674161508806460474783596456492212044025082727858066362859370197882940190339307113695992780964632190913926941135573204239993962823853671932029724088928708553697342651745584647934264058692337937863114321809862845324407429572276865827245219705080939656645256693351002031014936461329240346913554455743833413731487825005368038108156640990256940769782174835350051176803081007157478699813275912267836620104640412046137080165880092651399957275091200281420276762411098924159172454956404911181774153155268596423076436160451284611115143238099338419321981818591469738467411924428384093483730191209848704602183595974243303510926742990227099697520790756012092214865712616739396182279059857088393466891697646140302778027802390618342317071241685510524156437212231447577657417799438659836615714675220072089320682495983456235409912277167604219460330145297042127743796235776995199420231912281198561708848428258394510067843980456525505684506186162466394184782428568004733799250978443725787947157947447812582925692787043873660223954360269616351733480072268301788085691514192594407438809326881608243239399356113842982655195583099760190915414672944728798837781001459509774134833314694128701152275398954576342139189559124586083937901281994189521052092319705086765126866994601187520474743465015440489500644892094651467707675215470623458739212486171875961074693309610485063188711596356396209816255858587555071626561446862536446811162153966129874302710623490084662982952639407647867953681954728853697948282581961782927197795106963128944704495690207919875710296377235045241748940632249224212699537874071066284999837839698612472484485680474780087866094547497911528004935619425846543052971364004968434078447140335946954882486923257940027802586437791481869383901290879428187180256265956679352215755061265274432711009981615754369405115053122419020646997965922666403807525904952991992664741988571580588921856440969744769547041450097612482843765726186325056837412071131625782869862581750198632893478029387481791640637828087778326622964457833738754754216683103262412351001706781585371916621124303222019613317088220605368184004419708473048451120833634200403334177934207525776189425932177904266536013707255443155422828988979094026200404072609219034332353491113571214835287490038225437366804832697162118353578267502513883460565485331962701938722834781511471871527016159052592847102454021703448107439810242390156873103612342856369232562941708515517440462461217968190159327042463453730228570109568041250092074674739949279324297567649915402080054338684845888671150843914157245146518274868973064926498245713411792175623011140669102877599757603526269424809745655855566284259433013029587730871648660516254302080243894028218673793044744252594363840028877066090501494206586649809258893)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080734143406167983456963770077590120,15416493386689754228425211498803817,51427902869701938799457691149220631660043713806394837429039722,373574018121519664626545262,631625222361430574600788342190643834663535,23042055352555132662802367977927280,32026826679974988853873,10141789177232341224050741014639220,264786191116534402437984888,1383073708326049331932841743999413840654969,37487062855397693567610,168827615346986245890489293615610081916,127328348633584936485983279323180394697032268330285931984254873957487594621269336008733345,28272977318312670235145991279866731553893222775745870200654230528914797266,24990186706874328769009290004017875,3070162632316232565382242415316,9318638540931597531098306001391984717091457945559113020121,766338758366386134382501032587099192770191981365965531,83083646350105037369868089911143215838,1897343869461603366435064936089432537313882031843066804419966567337766649338802917,1259015561723345986250385418716318883924519468254718954814622452987240989248698298925593834218,83085512767594247349213178063123264240,127328591696932493540032937627194419986765389717224498643671305752506600339965708809974532,206047540632656930526934069142046421767,15165835351570311516604396534223914986965185290,15416493386689754300498198159340300,15543241082741717045650550313072981736020884743937849332105176483843433419477210805065,28272802078659333755999299296967782586039603528966295948554220382486180683,28272909946425807330959654895150375358060008322570417648031079572762964814,28272909946425807330959654895239589235866213845248422809561429262692430675,15543196618579450239792006486906104843783903051527251368154830248797112890108314301285,15543218857899466751206516430582847684411282740030343063111631121033401037278044664679,231611678281120214459180928571613205131648526363480851703241270368456204530541,1043082288869293176291495178943381854433125209817700252774940112773725033827912437063878488957,309522645737428285728437118,15543196618579450239792006486906104843784259928806577165083595823163030395511941018550,721437775160904912607999855618477291130510056533308350,15543196618579450239792006486906116817136602211752447529303898852898042579270094468091,15700862650290184226422231047119977249277457407]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1679978286472995867862145555789945378790087728478913479599590127358525330985670723661104168819321192803013438029803926724555561957533166223744020104131024268110698559854263972756863620813413091683808881951857195271467032313649963261160589934835521473991821851151704071726492813363777674919485593249829767566437434532645929047627437410007932683378086490863431527270972812207129673447616559432195266954643113355973910547250959394241609209768586997762468611804367222039540722829656648400945685653871549094083311676536036713792700180474386197913289410406014460837930584193487952545913988681100643379506618404610898796695003937289843018271402335304032202846405651640957910256919883072484584607205166583509097964179336868850057832714545292668696945188851219988373098594917775406962743772003052918721076673241010810417002080610788308657367297384284512352694402639867233093975692664237592841645969346611714183316691479124701416991301919488779698259808351675565293642842694177724773569773661644594354565256136462783785665368455791100798834077318478778903661065030081925822652924374107503678104982328188486782382143495015710198731417355867580141648956166994966571978233766083321645563759063333788574107731238484003148108049183097590722368957927215056335819313106053259129413118379871282145495184439669493832334949389515299951862588497744503081802409583591138812728973523758515174247316796649357769975705765940766842462891869006929885948283145701751945363436687814068924187616283945706372777474066626553866674453032978113419536233662415727305753793465650424559165725297619008102420890424150547007945731308114234425863241223231748332198119552856788325789296288797045823316505489672242196825430732995047277381376607335435136635894064023651153715822602037134081384854528514049910459358720046895507191353147439117609587811112272203708482868116946063885241102250701639532491334314169174018654879646871621363972757509484207642919872831138177366169324084667363882039673369623821244080279713981859474496372407903705301168806285375133361537094792018894007889366053467324449421464595985400884464703126052128094960465515598413852913699854403831624023825064676149020153011702695310450454630540554771432373590055398449514031768066387738079458193020360382135138512145014820886700831576470315437469942299668990817025578453585829854521524076768721249936497794053126795792405536436888331891798812752324571554888289838872330433255445944877165488615270696772808253507005759281846592572255565500985691464542066674172136818837937507143010577161720232112355249222668934498555565190813572509011223543290675964628192324676171462308133865248284265053275341574969035293489953911548738248235320706689469689672102073024028418223578307270598431214043075673810847366905593797618679446065149731883244168111848548155252598143625329542359138384997866691516876744597494263348607174572944870205859595872726201040928834066253408947184530148591625815724983954172858435748106501375036)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1897340247535481102555741208771152515805937029322362510849169139484957514855658581,28272963871259070317325992836587162972061430053956637079887073457971573931,28272909946425807429099234444777002579546939253354596155180801541366789419,1897368297116772499500665493226923373768666672278984806499586124151102415328687422,1043089252244616900817204863572738819162611919617247306993980186592010529828242205252499977536,231611678281120214258313726917862923921811464580003018276048268235250911327626,528271628771384592382475120417853879408370047199047566362396070388297182848385509228390587721803684770938337526330786,386678785584549981265342631078629688886704464845532420290118093268830229642292799143770075944582472517521126149895592,1897340247535481102555741061615651766911629869859103232817327066530084187095217577,438393919451308972655794901627048325775593531631031724529661718508068959185207289362134288601682189631395131198191024,1897362868478936790263574469845580799453000384413181488138575491944957729722611123,8544962707468598054454835484497161765928432943450663746304214449854436770909930500761507414848972,573442740220565630840677581504511183837930121014700666570621373554798610713596369826847710272116182922713,9318638540931597531098306001391975045094551084809648911835,1974350692282406358285456011833663068314365922186715143674238399539356345972019702114875086261241786336904310235841874650098194724319,13447936174925688668908071202195165664568355071104963660420607208378135785171100330211792708817145795316643846113366807822909374578079219,11419337388782131768566762621486776854951376377,1043088754617779186546811563558413505281499430934127675285024173753066189079940775706950022655]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 19404536889153961144284097883219183672735438261459885117959972900491986911383421905942381969486215081878303748479100225231169238028660895081662902401263371077374165487106454012851533983673379522625576291269803449204493465990815257442069737925035337868319000397289065717975290443713999671219889521796770816497181582859516489702659693807973287051981855146279389055857651638163724423518214468041253108329117176409793185306374593386324321234145855191430266855308853721445701133025995563843532562976064939185971668739233084331707171513563662743635269273281277123719902580727166689796102785577031962709940559609666598024364778153611887041474807153356959854132716239032977458790197363220592806977020515994689686743926120540965737295563441540759483535994502414192349700157240997295049913099706185084646546991859502278032044734063996132671736749806925183070802276050208911208162878359261471328316639133254567267983232634965824905713490056275897277266232574238384043203342103088488325679086352770537401389592268200877537812221058418545423303306723236254420842767768018785428206769547359795967683787911556423595022301267497635062377812261122040851219793406157761838220053633071534573256601025351423975601570954155121578058376184012274516305301818654022372472666529213779423147485864911985933108350457002549823037736423762062840374037681712633294432546591458003772682055937464795986781686581241724317723785703908957111948454276088255616858648769478407544139834532531064916224776812879205812969975664861651882114920871689086685579401160061279610797873925308410262349948828690406444974710937042613998651646287879169054076432553026632227425764539233952836422418904796304050765838380734840708545418385253177497341642796645293924584636351906877345587215695507870022672430501017161316798915551999033232197658498755855858297215483382669683465260443681125937962748450013130435041591009720517603484269690552157705331483075177392817371573854002039928391084437848737098995005846451963592844756943331284967634129729451949843443149615002655561913997376055309232966858403253199880271977456956361153458058780048770707234703663106080968854929012020778961057852411089897859407904709220049952149057568062735443363691461016977947435913254145534795133424708011464535535624618866477580197935531778230739724690606889544488071470222672889577128041521523485181216990512066175428762994328797421183905306575463689582189913197661565439737772160923295276401933572134664210832708579528410617696534989920265310896288472042848692510605646252625735812214120491446942386545381491328157709017786635261371336068123029290645858959900357736590423255136154066226315945192845125736577400463972504865897016581276514190536391764240806825345747905010352805266866237603242141020752949434286396593550129782494688410281862278083682501451793619736928674243903749228193)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1897362868479004208235413036886722506606722230626605920724953299736619163524707952,3060255485076772618114842802094,28272909946425807330959654895150375358060008055168114425852810987052120013,15543218835278523295512222561624760181550650234113753821538370304763710449893705037774,231612009672812622058390533847895780352269072712048105396586562907813293504483,315253480368122011018536926739117995123848763085182157162170457467774342340685619826118747042667619175884400349722623]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 195812528871065799873541246267440212679018443584626677807922949292876820939841318979509091093258021020078515983463038638698794607586332981684368894375512388918817720469330006285347464312464878171739656613469206066441552153224139050474067513027228612489502377859269952229564731819299853922060318554969521230299601165575118732033012676396057169395008990977064677596315234236499354728856500231365034940748322940908352533205611136166063312582958729320177420477939892615661226337492253186982312580874962373770651653118357955066732664474686139537835955606571418601332271827558682464650971364187798375140218070600940519410382243899877976209056944684251201906281404842513539965303469809272966266075001536515501879177395711428256448495180841001794892358281589925134054620746921438800742869551123689282582526251585470005386191445253214852851443996900785360263324234984283401276311053567428997969440293959991185410796231305154844577393513283227275765937233336636167897160294828701305292861163040760878167376571516242668321703403727994394899208275703226250146234333576352823200129365471706107823992758219011410000239789500407215530909547860584036592110364244607377710441552471097454994668153888817413142958882361479304895775713226358771000521332955121744586963196214370044749732695515598791196899013083283112328630258656881154602733692931118095301010867046906758422409413846490581406588894167350488415995639934987486635448007364835679562703069127514862823243618515502680500267924774048385054125917595624543350045305268954114145424153640514533436875668401352637199715667836237078691799369344901679036542009211107068431237586814621367878491849733342733286095557389484791944055550965796431160798766807912921763566875501821358869737335867952095917064817313934295842387278935045037610729742642843513139223809757222010577699053231130121506802771873904563362671220768042642753807701183680001181065729409692447889190830058833214865197423332518976008742495360315866961189457038155651668283730757206168749004339340948015143108245075919220856388533445380822713900450947099609922787353103761659337114551020727800446696378101275204393250943754878303768541895417087207405825341101664230983236472487064907595312235113840318977564264496131276726088277554496098864716688372193880264591565491946534886778142266471114600498541335060101803106268933969727710843948622000538908224922458474475965236595340964269121570754103238223511894607918457771514460823392106945051178814279361866503948524812664177578630244274398586255873072013624140582000202211310678029396155110721173197014224664506746894841374247085293923184461354132903378444235108799335230712258549875689527989205172412280465467813058202941524532390902155086272065549846423774397155813109573665662116922122114180531078517730785219394903969761405)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15543137328507074054160382570430952188017385767651483858812580864834867867835454896144,3451282952444556558955035997943161054450684577046888967995209448077396,28272909951365736015986538568347248646247361586503401243191693101897791859,3451289536070140759750019300921907787877863906042922659947537945770476,33059411727627567544814,12489637024093453071290984249173593620124318197,127330048883912431625560222100308729608720934921781458029459261753044493121800274648545791]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 16229155416799070733733949174244266090625642931488779295168794682541288972285328436036330021927770485153922661956218111416214809557485025488185740707023119105946711264493197457266577335422841490733836385515021222153629759328295030612039889815907723770366291229715009275737264000396166370058761860629464042444432366393810313329299722680684622406238027001461700414062715689738736428455635902517334112740291449391781520630695355684144256112592591738690288973640896977917552588523441744716486137973488152948536375193208475727800500424582805637873805041224158899574947746606008715095351099833566307949157378700956424108287407232733822556770580035110167051952295817567621045198768494917689045060721900671243446720425577200823200590105810112379733086796612727389253140018544898851795176542947004886507419874512520079495390554179785838456233914745444425192962548950767673686793010183323623431135154525223569585724458204226883722491629670468259812088519492000894536251671926127042164446101609126314369976638979413482267576647294094751871670495103730697766266259165262884267983442791538296997290912928360752955696690094761848273577150327544834163967408155124309329022952477303068955818013905196964183871843607595498665266546337506712782764014268637049443191352333877868981671877524641602305806306261165787249707108831073823873589633679404237675666417976661300900022296302901396810075285676497988918026542198706572856303997757434572699994791845787929456894658057935400796155215960490990747230683007463129875868948404241820299566758244737652386618713018486283248905408827576266530464997499896906152740452106749143761327073120143035354988969735195593492881323600278983122051792731173852058706736809972839134897839593342142255723951688517268098179785352786583779207346502250591025657899325685568672635925104102651521192367742910302571091283171382819882339587868080191849251084803775816002131936823944785821207580675007128013587398249643828585486515497250412743454076114476152165885186860444301480518120329944418659704375904870413757478591574942686538951305947848432136747943773191387131995884530236803643054097316949355782475264526151928486652137559985538749909530077535984400758929666224947809441959577195768062096003251810243649033227321795253272327387259602859240159777495376579146404601042225816414140356478042559248255637837128031985060954088606628545364278835242403279618646624816695723013851772164041440686557748681824230532558254152296234962754047293979602944230854287137907064797189983213162451595817712543794389652181001307438499461174994379108280144678983001563576086109565315905880065005608136762077666608600022203602606431616115384762190690102638250279287490069332150229062684420297319245846583338760231235819750743119685126828243517703880)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1897362868478936757352478938103940779722975892983872291997358189599831331152247315,83085512698250257613679501540418435605,1897365580478335363221706855667084983099444608656464089543257798551197206534994454,304674986644530335118047768,573442740220565619400725382127082778679260559625768254722065031314082718421300624318055899755239292451445,15543196618579449916231507460947482867490573913833485160523500297132935759550938528382,1263089635194080776340150095324580046188882092896537568486734823621177932944864748302922332838,1043075823181411794784253481997262661025308418971008812131977779626830958493427538529652194000,127328348774392640789640234610359048347544573438554696042476981625517981580231774051416869,1043087758939085629663665211171218184725548652323366403254217168933414950494347030283684559790,11329998273769535852233169433954203348508130228,28272909946428418875000790946744570117529139222851629322579747140518460349,127328348774392640789694157795907667796742962248905488750301151526010820260936014334180299,10142353740759858429859604718566350,1897362868478990728257458901658436597187835431805384317304007048155771166390139877,7870416793151525603732425051782121,1393924860663931866160512897071931819604972,38483145927138658930632507205630528659927489216852793158405300123779427984346707435724650027179183769769646930943]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1238453066158714313665270539015698820064980768900957666434782105286451833068038936100045713059075745814226722298492461925300620696733566780889076208295820484870113530438595388479871569072446980793354987012204217971069908911582991260052203097420994344502218193211726883158092006044168301402618823128068393456090384079387555569936691485139799628752883496744762979870870172163526799722365153885412775336397734263210366948797943951896738542941199177413415163327629141582511188719624502485397925941010626115207528670110893006092769381393929683536064108787627769330153030259055870234308287920295494713715895505601847217743280032223983375173776983135616374769737779724260635797738939953414017043706622913424329338873677946671211820961802462694233803334960290636775515477920600983876434344583385787704797073849119115456461888983031000525369116390337424993041377382333021467686955630243834522766004305932658302599578682249622104356798464766903417306576524885109444329331552783366836218882236495461225636501832688969298565814244051528780817454539732020559929927179663611724826291608645515140388259835131346825703633242070702022907635801780833430618737621777437303234052055116287490181545010615037119731088590135997866403003933446038583394598600738534395555910682522938322022915903109883870928745439769981781013595140849577878122157917533833125715890702728591546394398148586374987715208788413727135443094236524836048988091143787114889874305189740885151762358927900556957641437905397970524200988220207523185779144698841616515020363500410488617617543127337920264889755897970729337458996297237477524015572255582611275474963025686841596250515653063153276082857826298500909332702925871664338861346658521681246103807298396195477303668668658560341762993900315206875116985953582749968299377083793124908506739139267942224747602527181093504759270802863187346722823067042445838397867325331659769581300387884806865289593910066484101664850277161716218207978407673130902781273338855233000125440659924248302079741008834768061203612413053791337823257274401140820680618219685065994498357780270115571270133742994743187058967466882445435762707186811382194367127292664033587260912249374529093215387740900694309468556332790639272387890095543252076995258295364991891231063692625285854091399297492070295793866164130617228601038817404237245668724409909229968926209062756245294027644382550991707085956405693835111942433215861243946335492812610718690722718115928172574540071428211152401098629664332358879474940124002538668838943206631889036096063540988961493052811243508971816184863426888108786543409105498502841841030323640256858026076087027087879583274663494275251009028644006009870364275698834134666794894866480628642977445041089362629938438810207541940145644659517400344881684553483377487709565057798244844273310277314537057575375335470795595548060628509471143675900710283184)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [127329380906187148682934753658018624236494065763526949881848718577309343219346377487956998,3451282952444875350952244988616280531924943752789505532541471965494389,167500902072844253170382189430460857463,28272909946425806840546113848957947918167993652479044956791286992714251621,8544974933663831250825390449975380349046983362783246603580855866359944618976429169857574416072052,64474698045615839901303112747602197878,9991746634287020123935197875869835074909388153,231611678281128443387547909787394278649338249709560685523943511963188033666528,8544962707468598054436742418387163420481246342467920263453085188312673242143546268479754685300223]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 12478582707577360530194051138476719370739906534621026780739027628162456187301181371091414988190491499090853221713406299064282600228084310571237289427747376948916754946744591990393735180258527415308272574856357337448619510415239471647488975806031610415094652502350760875265040587489692895337158169282112891158989964645181095970076869456982282892688056702913624636902532774708994745332207870383961461669156015460940959685587733818288062037040432069032500931120472712344593632423444463028454455001992077396126277701546262379239963366103071067687859757216016292099798818464274133641697269035283752635782196894182439424811750672100269103528639019308086304749285344966843084437946830175373187180410858359355890084465625847052117509675924578865081519737841332043111639467856742641537528105745592285889324879184368974588283903877997145205000278116923739285722998663149853375067778875765934229534222736705234436206704282073650908029214455030638700272641488473511305421862409109288859113652520831533099267160136860801870381185804190603751697210025670881527260670903621403595171317008645071695769846703417486512025255861966893783055399669635984346782963580608896995772565348324026869901366789901477521376030444891547370184244528071525184137052290989319179625321030373889271108520169252342214498224011996747646578168294356415610120147000720241193350013127748168128676296613080798139616902471384529343700731723780613848952949051134922382215164972004793732715998456471982484097888477346225887310261466989616222915986652729698101041124059199352658459006496599955907201132161423434593416358229032276601089992771763538377322413493072353292913629531403308938090952679075235794793537294981729630753327395616455482608227352863615391087632655577779962751848318887008134784736577949220059563348835365501926728899234039414931728172665027265104424400960595046173246418936974048152065446683082199917226889944651697855414494922397620583449861158531479694472299951602705472848654667415017835791383668062553349330305034154971403314107903007696013641318633441999544200622988381804574078469888266829739126573180559329237527664942897542944915184636650432252378976696110542342971813022113744132406738453582616392329586345390854171165770742356828571348746059712789937997069071654302876494920683218295851869310232919780711276681600115358236249955936982528367767542463016121138414949956838756972558410075546336601860929940812037219980744867783639196364879323387078526438859842161722101957631571021397062271333654797861686576874402517689112073500838394287232423039330750994300284150008212229566238895903489121702591137681679626028566506696024884950443798499085629855385146094903477660210223396733710380433372557554029723562776682304439189384079571630381838332902447546208628224735136055171961338425714336716469839653209875343826533507073)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3451282952444556499090101788202874501729224010352911203259886655684210,92811777271221848458164046735942683209692200353414,1897362868478936757352478840018235468648638346805265040328747609109319733702737626,127328591696949681980499692626618977175950468917943343310473499059951597237210450456526660,3451282952444556499090101877416752307935014090661294947926750524260240,1897365580478591490943772825942175013052380840824055491346765564985364639264980925,231611678281120209637753764650663509361967751455307059913169271765523248365538,2268180606174307294660212998118,2416744297419774144188091252711,103022634194344050489710086921284009960,15543011307810661192136630776755419274540071806764180802521473428468779670414072889321,28272909946425806840546113848957947919497465037179204649740174819987472374,3833408908203373374537142763723504706161321043362837099715340694982093285935664744650971035078411731277919980028026437631]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1374033668323760948300717487601355483153127687348935322662035987702542992821510590276991349353876700194921397053795885916221380386966554534711279257995802521632446564217277638713906970927667443541505154726665106783476139548273969308544898077500304130034067133165287564797830919643184143326970091897016014278571183218551171335933831317964153594491393889681024253183091230254163636527664631433355318926543272484820228218971019093672797057348176787401338860366111475748815913724821921769366078076513511495335350432262836405921303026180768044698553478332059400657412594980527885244864125045656964235241153828096708410081320543640595714585525417558606393773690647378417805775303014668584122920415039674483348687902057195770371891960517281274862746062230563622388540532883726891246743705516658721360818314077373913406613342301461045457660321170883805668106344915035050559561379311141352243560209500453373839862597502702150059432941856472643301025490478725348112617739367320664498876997344241873185988178292231260227681183052364281680658066436124292423734828220991099894494341557333199529065813907721407135011249482463388148683343815101539539283909787012250649147184185240519200306314678150881230019885412974359127761311567011680193878586454545906694791195901354536260362155289786286605676485820357780953139664646541378343129300184736723976017619348376655794439841204206891006651224614851285817896445726335316270670084461012290325886230399973684227943243552646900182096704462909464277804707562198018295421676481057521504321605511407850333067021044288040327206406132028086406174523366035542128067093581514530874575507592849331683824854347367842425119424938958880811001718666234589651240152778468523425366855397002494081434071051951359049887391777043717775465297658959365364295346028330937473688404458245951345867364469826608731024125244806915706036201952282152514138381114510366572890446175137701022947510796515754801709119174310991704752491224372970346233158846783432256104918077904756632501471277956337564347686589966985020416748123612771210469343048007823173560485213077564308537794572416194853051512216429591296548004663749265329942206199923870890603503711760390449719438562559181889194557658601433270232763070109010402451245566645753652324752330090362679873825597495824537568482336291342570407836860530780786705249536446021037982474154830934280167093439385813285347815724445614318665377588565455860478197113885788547341154863146226083812474785896415995305346350593197410916075161216665687301999584543799098783163142665295955135812871145333856322482218329271581720934994538533681549401547640162300297864492416656734899318831053300639532399745994402144937193331738421146500229631122074034401342638626891830317683659842851363634609304671119501518329548742413501093044780920293494485776869005188672891575318935090084769660245550626196)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51428123549059823487453294751192541304566154904828431867756723,3451263203979461578229110515259740675011420313739219109627337219424438,421294165672377008426017504467906089031493051093486788226105393335,421294165672377008426017504472559360869514096093893906176666419384,421299991582920203504355161582815468948307202081851411857237000379,3451241808402307333544048164705586326896145892228594642614748428812477,28272761638740940188784178451223189771181910509119381333751939324338684097,28272761651909596863950286577901565443060658172025477972873885734702858434,3451241805188161510843636949276814287812917686779709402687672876449988,421294165672377008426017455459267450532685338301175595006507794632,3451256621961232356263031458376986174812007486892681964298556465397985,3451241805188112467992443047530780833761398867522133991848658013700509,206055327889384462457910144956625961376,51427510458053834036379083918367608702766306552274314423353761,3451241810209916458938212282923658591557033170709386429490220713820581,3451241811214865812642486231667469188086984260696611617786962075632038,421294165672377008426017455459268911054350941929324021403748319655,231611788479892338588699055934632828105754134089364611608857619488598286844328,231608916935486825241313717080354637150450288654265651748122213822138927727017,421294166408043714634255333144696938966960000240615347901367763371,421299790715664671130570718837553926302986723691410137545511453100,6277859093948771837147877037208318259044628641901553041837,421299589848409138757009294441289773186586094224483523191932633519,421298786551119299481723588114875094189668065396536400618294526384,421299992245051066801514679261115398749718895806778256811673698738,421298786379452860506564752776151896829996810302619320785098949044,421294165672385990084641959195135034003174420819236390963350782389,421294165672385990084418940850790916312265943126262951881007350198,3451241811214890335564295439142892098120565203046497141868266861281719,3451266496193779753835437531854582012240140252147603029242109104144825,421297179441342750271372963153807143751773833227019409920336249274,3451264848479633581916707058010234303453706915015320139804629053391291,28272923434626663913564941055139198889109979185353537953436699445693432252,28272923434629476104182251595829840790238681088717845684475471243030479294,3451241805188112453025934995122318954439160450304629174163750601540033,3451241805188112453025934995122318954439160440632927253129169023517123,3451241805188112453025934995122318954439160450305219506016100465689028,421294165672377008426017455459267450493061577815994937937949999557,421294165672377008426017455459267450493061583423805136346727498182,2119690010316771124566070133459083969712331879137333644411545126641709199397437895,421294165672377008426017455459267450493061576930335032025591366088,3451241805188112453025934995122318954439160438214190170184370467881417,421294165672377008426017455459267450493061582538361420807595213261,421294165672377008426017455459267450493061576930335023228961538510,34677824888080980580525239387074898192069216364113800185476471168963625425,2297546659385288800736675166432428596174954579572901812203660251812515048382710226,31364986641621509962556556573181925974892278330033649041026248490974364115,15543011307810661192136630776755419274540071937424634656705696025255459972903875822036,280462238694493261808676167777396068869013009714705208170762822177473094926805,231608916935483533026823860060504366105307725175098571983759626996608871842262,3060848111637677160968855099609699284743710314496901711511227643303752594134614487,1897340247535481102555741061615651766911629866535951876006745431346666123738005976,1043073832006327799693175024215493793358088346910289205692358110969910801869629547841151615449,231608916935483533026823860060504366078079817692376937989694962703000983749082,280462238694493261808676167777396068869013009714437811913056104418697938682331,15543011307810661192136630776755419274540250354296526372282487004580452057940476183004,15543011307810661192136630776755419274540071904757527188926501374209170772826363183581,1897340247535481102555741061615651766911629841943124543772940751715941801431843294,153688423061931883087205251308144395010317317902187372413894342405669066070397741568016863,2104868622894394651551853047377971917507113321097373155367043693552692872285307360,1230497059633474455310464938950570798100104176198518583569752447836135340158154649237682110948,231611788776473149713559756630742970969362027297079733741164032488412961227238,373638685502646137813580944776574619719691200500476536311791472072815260123625,18335835010627853587904977486782171047991957815382685110647009361110793808596439712234,3451264849885753410500631257552918601357093002116123559016482659549679,28272734678795679010838427816174360382509680798035531984685678223783018993,28272923398425161378548912995368113240187029228173885724953325745187242483,231612120114239082563600780654867532379435801110596800726178171560020822376949,28272963879485187033083432227679607886310572478081425990738041092074029561,3112722967615994816518614900893591467461986161983981254946257093436612158434492923,61480882287568029341005005823200397576328121932337164694221981952682443500271110609457443515282245325911430251007]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1422526903650375289224653380946746033641512015312887319590273624647573563414617342308873865673866414958553321344447075464608915446228395144440387907437592922749356018341917717775436192382344091563889031364961784383320152001437989308363964365754828109007784449658891302295113226838873718591795157283364949060299074959776950246075921861897857447374775208877564067988429126208866913721648870891570710992215910045400452976434281286464680521549277979727421077809494259677027535978729670985347380873584278959787176595484234891960258784395902349994972730352029461246044722197826744431152448944797476044283291647178298789215488593540467113795752553895477228153411215980836264619972495068317301587051822826028285467975991639112698816069919620958262268425054451145765493006332080006376341943807208981254035924355538698222908782976521533094326755249408263386299980492397604388118248592331024620052080338513887868637040810651368313959424009741505137572118242639492670584999870440630607690731600784854397777297772410370073051054655973170152112540587712138949424948804595946345243473703976457622526255511086482708516599757172548297521681883928819262485953133214460173452897431705137944618543792664889112304560028344149686468216219983847250059745294085407229986668105680950650875681371931766222804909759815857760375759545742299891019620967908666183610373636542592163206276885838625556845575942417947820676641116778457077752542928219826354301011581422262610721040843161777875103746219233596639917584464494137178622489405764353078240593154920275799715869438970207405522425147211030211884035497350439957621396446061330543323753932814655818682970237593012570543017358141405280811139721196879446294428018659133053267954315832736730845119260905609788225838425159816998196177553826895670383124262257430152979432582326596632767307233841027694868581677224318812803290926707271507405474910151406667222575097067141349918681324731653173495644120413586864834304250739836832418514196071279255949610663023398956096075933522149610781550575301220116713547427665648593494275655956613581837187514744014928734430661794645442608063452278024867352524406784836773723586804992577729638050515055296475548608514298091762842823801714557505137262045851727386756272705935786330547811523588326172865330426760946701638683860499283566684014074692075128250985929586629298593824038047803814019131825662595458524765252245428469079414537375544148853111599333910373345073289467876693940651978400572609972043701289245784521053043423313333955250137938761236551475889643151050217765861576665143296085270212507822317154463650676751690145487633280250061798513111456286787106105762782144796606777921283566539680985541460324371696421048555527342622013009861015427196003038167153580502384473383062963094597595678881576863533098208130042526099950433720817455964743025082261189250163357232642670581089363989498630831021000878102908761958223396784833651372634660674938209307653363121306897688416479827550457063901335459921960771595947741535004355273663873496779370579846410063982794667813598977713809463642278637097406688315157385097465956242203846205842426799445031527707022295548546451235080387837860731408172538114490398543542183751989280686840200339969508600685277997172212462214413795423253724413999877969535436637)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6277772272711649662643931142378858484224402560745701557205]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 470 s25 16896 (Replay.Compact.unpack 470 16896 382168685802918946585199224813687139956347093970659786757822678879036724022080147253549270348605150261379205064640312823004742504917483316232460433934294094980935067134188438517067374143983074926802118669964411773235747135293449474557782572898247883133747304659702205529580842614690756247945520558698114826835902462052919705150716595496593048086853178073296495941196626640310939058067081369963017930607385968518513991609687464664233929313907794861768901729026838008212373419280090374489206415524095393149399649853240463206363510547926025967765179387817181075957158630067737447647112750021920748642127081645115688661894501532015087336390948840533707741392977089406396107506208254213571547048382597083686079513059407263731685621376808942903444206907079362725459651512385341684522088793893600142033947256525638152134546705013214130322245832588522261786116199915519366492165310287806083721646663239440232528256772916792623059413233684530623880652930226010976937409418110689961883992808766341478491552391549172471493689272412922636564974690774280676351918769342956345147315462191343468514267785152681237208872182321271686470425979847893651241530425581645312721781717272783297331275563719644823479224804022581542720155980156256083571318332943977640282791907474147183107406156269552958197330562740152046639924959465245416047830274870862278141925091670534201677341962785937232428147128414084974614034184817009199302548929678191620895933844209474040823831469219605893742085495706826379706614208438473314318587074038696921455237018424359441635429556863571939788555341553084244426816843075734613762151531136649451331152855158809467227360650042308741711266104358004042067815857499744164635893201721412702030929133859727494205231435481170802144361016375258059517135517183488444517240619183091268398053804468321550857721542953352978884530306414257932414163202132440744932709447998641210972942069108621716771575387540226449131988080149243258082311892127940709574724298220308178101160735022251022788986554798862424758322606004902297086083684001251647468114325327616514181256430566910060951170404839513203501503093945393531750855966679866935181794196331722856667097794110795195279474608329902510367733386768379781614909279950190885198818521165936405080654326250584285469007523376493923154575567049456704623884817057773391422485123066882682870846681728162120722760153884503574363673932097554278947218387801848870142335620424227049645594314720339698648915828231397372225837624259338614191737747955196695058531132992073933217328471363958342614544614193739174374804846394676246040436558808147137630812400826416892681)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142103675809984530044469123456264333197535106964008295322353664 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17365
  rw [show get s26 17365 = 115792089264276142103675809984530044469123456264333197535106964008295322353664 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089264276142103675809984530044469123456264333197535106964008295322353664 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=112 ∨ i=120 ∨ i=126 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142103675809984530044469123456264333197535106964008295322353664 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142103675809984530044469123456264333197535106964008295322353664 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142103675809984530044469123456264333197535106964008295322353664 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=112 ∨ i.val=120 ∨ i.val=126 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
