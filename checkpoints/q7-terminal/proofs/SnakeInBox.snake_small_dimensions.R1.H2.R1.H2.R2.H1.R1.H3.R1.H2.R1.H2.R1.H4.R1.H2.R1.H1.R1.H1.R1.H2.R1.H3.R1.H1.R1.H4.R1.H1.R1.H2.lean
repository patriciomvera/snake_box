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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 1204243)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496403) (leaf 29138736029715)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 46732801122323) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 117108257235077))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 30238247673875))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 118208171548823) (leaf 7896026202252887867526)))) (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437539397651) (leaf 50029725442067)) (.fork (leaf 50031738724379) (leaf 32437673615379)))) (.fork (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))))) (.fork (.fork (.fork (.fork (leaf 51129505521677) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 17044242358287) (leaf 52231030431771))) (.fork (.fork (leaf 52228882882575) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 106113677861009))) (.fork (.fork (leaf 8264866511433774596240) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417767637123))) (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29139809902627) (.fork (leaf 55528088969251) (leaf 29140078338083)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156))) (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 30239321546787) (leaf 30239724216359))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540203047))) (.fork (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)) (.fork (leaf 57727112241189) (leaf 31339370061861)))) (.fork (.fork (.fork (leaf 26940786647049) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 129205167055019))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964941)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130304007577771) (leaf 95119232770189)))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 130304007577765) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510351) (leaf 131403519221931)))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 26941189333009)) (.fork (leaf 62125695688745) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 62125695672337)) (.fork (leaf 62125695639569) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030849681) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607889) (leaf 1466419)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 1515577)) (.fork (leaf 31339772813353) (leaf 31339772813337)))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 31339638497305)) (.fork (leaf 136902151184537) (leaf 9150418326558640242840))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 105015911211163)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 1564735))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 34638576082975) (leaf 34638307647519)))) (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 106115691389105)) (.fork (leaf 106115691389089) (leaf 7121298999747529801888))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)))) (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)) (.fork (leaf 40136939708425) (leaf 48933703852103)))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 59928551710733) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 63228026216531) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51132995625029) (leaf 51133264076869)) (.fork (leaf 51132995510293) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))) (.fork (.fork (leaf 119311307530437) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332425) (leaf 53332287332377))) (.fork (.fork (leaf 53332287234073) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 139103053766869))) (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 53332690034775) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 53332690051161)) (.fork (leaf 53332555800657) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 59930430971973) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 57731273498665) (leaf 62129454243881)) (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)))) (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 59930564976683) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 138004750229707))))) (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 68726792478821)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621)))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 1957999) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 70926084186217))) (.fork (.fork (leaf 62129722695761) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 65428660215863)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 136905641238713) (leaf 136904835801273)))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 68727732068459))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889607229) (.fork (leaf 70926889492541) (leaf 70926889361469)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067180253)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9445872510601273245884) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70926889525345)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3490053))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3178765) (leaf 3326221)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3408145) (leaf 3440913))) (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3490067) (leaf 3162391)))) (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3326231) (leaf 3375385))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (.fork (leaf 3244315) (leaf 3326235)) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3359011) (leaf 3391779)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3326251) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3408175)))) (.fork (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3342661)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3490135) (leaf 3211615))))) (.fork (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3457381) (leaf 3539303)) (.fork (leaf 3391851) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3252619)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3383707) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12482723847))) (.fork (.fork (leaf 12483354682) (leaf 1105999)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1138767) (leaf 14227767307)))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 100065222246416)) (.fork (leaf 102264245534736) (leaf 9664323600)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 94568200896536))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616)))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956)))) (.fork (.fork (.fork (leaf 11543371820) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 100067235512366))))) (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [34, 58, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [60, 63, 29] (by decide)),⟨(m.upC 61 0 [63, 53, 29] (by decide)),(m.upC 61 0 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 10 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 50 5 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151735020720144,151736094461969,81369497767954,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,59379265671195,59379802542108,340889143185437,393666775060510,464035519238175,94567933251616,94568470122529,367281180872738,376077273894947,376077810765860,393671070552101,499224186818598,19596021799,23354118184,27649085481,55572729899,57720213548,62015180845,53959954478,57720410159,62015377456,62015639601,57718050866,62013018163,195732667797557,160547220000822,195734815412279,230919187501112,195732665831481,230917037920314,459649822396475,477242008440892,512426380529725,477244156055615,512428528144448,459649820430401,512430675628098,477242006474819,512426378563652,398961164933269543421546566,58794086471,63089053768,55033827401,63089512522,63086891083,34536232497912903700557,178141555494990,178141553659983,204529834561616,169343313154129,239718501879890,239714204815443,486040249208916,521224621297749,459650894303318,486039175204951,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,59867893862,64162861160,32174977212080062009449,208931102888042,195736424386667,261707122053228,477245766996077,490440443531374,543217001664623,477245765030000,490439906529393,543218612277362,490439904563315,204533591281780,490441517404277,486042933760118,486042931925111,490440980271224,490440978436217,481642737930362,34536448719079703908475,512434434576508,525629111111805,512434432610430,543222907768959,525628572143744,239722258862209,525630184984706,552018464051331,521231599505540,552019000922245,525629646016646,516831405510791,31947657352,33021399177,31410196618,31409672331,31408623756,33021464717,31947067534,31946543247,31945494672,33020809361,33020285074,33019236499,26577834132,26576785557,22281818262,66311590039,67385331864,65774129305,65773605018,65772556443,67385397404,66311000221,66310475934,66309427359,67384742048,67384217761,67383169186,60941766819,60940718244,56645750949,302267762492004626020765862,274909317206183,274909316681896,274909315633321,257312835670186,257312834621611,257308539654316,556419732115629,547622564827310,547622564303023,556418657849520,556418657325233,538822176313522,261711418069171,261707123101876,560817778692277,547623101763766,547623101239479,560817241297080,560817240772793,274910928015546,274910927491259,274910926442684,270508584964285,270504289996990,560818852565183,556420268658880,556420268134593,556420267086018,560818315169987,560818314645700,560818313597125,552017925607622,552013630640327,379611858025047785011482825,33945864616760112255180,374793864665728548109258960,295012731564574974149791954,2525699939344351588941450088660,27451673835331179581655,309522645737434884140306648,3367337155829698736959615799513,1851340786573205404646491160354512563736794,311907879299243541086212316,23909610725211147210973,2416152799,4026765537,6174249186,10469216483,36780085477,38390698215,40538181865,44833149163,3490025709,4026896623,7248122097,11543089395,37853958389,38390829303,41612054777,45907022075,120960507810044,129756600832253,116561923903742,116561923379455,129757137703168,120959970414849,120959969890562,411265404080387,411265403556100,391704363136410020340699397,391706724319651455163306246,33650536567599693697288,394124871286943072905269513,33945864629959086248202,191337842970891,200133935993100,186939257491725,200134472864014,472847183614223,481643276636432,468448598135057,481643813507346,472846644646163,226526510551316,235322603573525,222127925072150,508035851194647,516831944216856,503637265715481,2525699939344351588937154498842,2357267556681259372349974155547,2525699946428766109927489311005,110874169630,37635807919851809476896,379619974628471217820340514,111947714851,110337102116,111947911461,20203726429766389912307142815322411,114094936364,29856974723800339790458176694391085,473913975381508598435877166,494455678061052546466844976,24339961177120204072243441976840498,24339961177119318538449310005236020,2535534551182010454857556201781,2416735834053376898483818205494,2060145022143449308805405741367,113021456696,82956423481,2981099858849717077200128315706,116241895739,1911609144309572047243131523388,3050424500902124420003460845887,2337464144601039569515252420928,301056917940763964056211778,36750364204313750999364,20771653705709708026163038458679621,278084965896596592349352263,302267613945190947773813064,126291426936989628764777006963582243147,2941442254491758925938220601678,3050355591687630447788254073169,84567363923,102284235093,110874038614,309521760167592166357209431,1709784646780773366659653855012440492937561,113021522266,83493359963,478750269027835068952154460,3819501137640591710,37783490022612003590497,2198811231504886504404969623906,113022505315,37783417958417406103909,2535592580064073812629827588455,2466236504464184582819367489899,170161387127468202615645079795671437679,470287788290532664729211249,309521760167585565797781874,2535609513438380711120368800118,36750364151517326020983,67797605706495997883648211980384342395,3119739471842978618173023195518,170161387176959206638004697094633230721,309522645683402684265075074,20771653687573164220604610439745924,24015492190628864552925920927945093,105505788294,170161387157184808187556202357419348366,111948763535,301056475002715806500065681,309522645611327497235796371,309522645665370692764242324,3050424501049752422387882791317,37783526058004213338519,102286004633,37192671763905632932251,111950074268,102284038557,3773381483992414502928971338142,25151356591633120091278263918104992,2535609505025620494823520702881,3525801946881099906468214346146,284130628156466261864092067,82956292517,19473460629488236107154419025318311,83493556648,114095002025,284125610047548079492993451,1881880445346907620353327534508,309522645665377284733538734,2535609513438380752900200042928,3050428136091370625695795515825,2535609513438380695726400180658,24339961177118580650671964993720757,114094805430,20771713134083672434164164746613176,3763492480381408740881655828921,302266581756288516842918330,3050406367162458202950262493628,309522645611314291016176061,555392668548685884668290331002590109766079,36602664210315653419458,23204007592449161808782309384982980,24501695552863879513411458949484998,25475914766626949163754738743677384,25151356598886822673028004585443785,30830530399284500837764638853992906,57159562523592106204728568221783953871,4159629665732441675994727584208,308312391481982579375968721,301058836456188620449812947,24989077542822864908519858592584148,70456386216624323759461067773664432600,23041728506159402222755218484400601,111946928602,372358007887384040822149596,115170382301,37783526090996810486238,3050356800613450062417428124127,3050356800613450082208637424096,23041411585044945912668983036088801,30830530399284500837729454481379810,1938453072505124126963317885601132298506724,479948568225676996370371046,24989077512599129068293976579412455,479958604479581744309408233,70457359891139638563532955323616924140,115168023021,4248716608564269051576838656494,3060294170850303987673679401455,3050424501049680358194627777009,116242682354,130087472816109308461992601534741739686213767533043,3773381483992360453135567294964,3060338910847023991884305273333,24015403004544226530929624579445239,25475914766627096899847914417197560,1938453072505124126963317885607733932200441,30830530399284500837764636974944763,22716853402797709424417319644860925,22717170333583424789525594194350590,114097164799]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5125168302643509595469582606892559069586397933172491726023132613916975779235589373003012298063994477228613999271201628499030252202083606099916667983255215409540676478347013210273002147414817323449628918882906794590250604767397534276237430316647859549582739632824921831293851261232122278059448344163138145890106322161033106376939914915936862550987913729353852665403366466588203393686811959685492789836957648411935903805444050415672855903126792674806692113941209612571223543026904294650749249139984182841011995128401209896712203596934662945274825886519603301952886428766211896205172871918161012279342194485639440762438771247362098235090433604696894263244518497086577454768645523862390414140203127138938160224697823470190219412263828836088584008938287798714141137455842826104996303609185033763190252239981397851969912893067491281806136335693806500410529075495962252561636147592022799866653154523234769414204907077366092505396913795359034823747454021389104296375143288343889315323398381026189717135477110281480401535007795306377880432144232640725783001545692987169725157146299991149005214866498891720157236452884032876040612776076395794958398925923365925389141546923807660971571681250906324213513792486007111299072834505971285716072579535107548808271634917986765124117475446039620505864323900719580503586195407850662768775459227034537204091462205508791392833827571981101976844551787085940976633595881005342420768496748264856800023132651709233165325831028621593545902751396793075485256824457019595155281055305692314000848495482822184738074954448075700511767857486722558189298533254342969203698710210031141270567415471454645552355115868503843065714239790825587078751838248885471539986099874359886690800540570582903512429458139392856947940841200967278531200214102036399393701726258459427704916860562565064925840626418614944393143741794873587890497932546609506236929585801944737361100856203698763533684457234084962113633132227976227385901035764811860518489138270346326665564981280400335047246662882446581521623869095919456049119504256876115345660479838722129231460635388631894496653575718699959008980235216658350567969282756385542771245293555808916659158179726174111677798404257835836346989243065099670330283880729938179001343710583643136849640236068659391088923513300840730534750451679817648272368831618786629475755256382972396242119968849277060596526316020675740720487798753987061243948523564617766254138701307524467459481733440457673085158417041014100568624209305830338440679378315438349255557792574139019185393658241011710610113745516613306793171735516966576100707963452394674653824094193431154029775015647150525893455531974315263577074336795750090462942096810230712947318296688502718533102070692902755689966137874270469400676615232566658752655322380342244445786060206005757461840851520265663585392645202465316113403898696331974997326702542650244420789036892669140548819806014065151432726920190768254459731364001233569385312426448625397648494103835089318968207905176422616177064981100326057213112912350083809481470724547354203878976262512394086425109216887604200201452776795517625153882781982309540288048281580932271253252566314540191883174718373144001336920477479416154193224472692682519927137518794387695626710480990037076494367798192117828948788124606937009951756594218413935869820435457840750875678131603439679907320564706114369950545549134716693120563703208170842096884968236142721971514539036829274115478191305478154775422228054396177643849124850680254529955790345312895769139791404864920696716441114383568665289919295414444533378263547105260761949103237935030185552015542693220313405302250518541906859599309202992175334528797402015722448592368412623398119125297541724883023988669899029825065893591101896854177071334934281167442073725958403962672808218672590812533349949416938098569793879357467478758759213808095330024196324727308043567875573743996054254991501408227188611516414451715100431666383213349480316892261885498940709287861366629132487834930414753657106441644790964484934146576756731933538134979378521498700278392265105482215011840672192523195824197014753157059928411119312122767540847219194114844030753496505030433257112219805578747973758733053549071279445174391527344620168593634564871005078921731945356014428419822479756536618446880836654819077113881909893945118851365809376513975878498057974430714927239426506770706933204493340427260605547645482565634)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115168154112,3119720129029576518541408604674,37635771961429442105860,2535607095586705468456820969989,83492639238,2773151319101256880726643184135,116242878987,25475914766626949163759140548284940,309522350535497500080345614,309522350517419321306485263,2535534551182082505856134976018,2535602251470738844641315820052,22717170333583424735482398665904661,3080101211478870072072065389078,3060299007143878265344639767064,82955506202,3060284498263155432327999656475,102283252252,115169989149,3773381488715303467134850044447,84567298593,696981374102783336583550534367036677165602,25475914764209097614608468057952806,24015403004544226548948421135438375,23041728506161468258095874416710207,84566577728,85080734083956028483959120700346536514,2773092081588683954088936247878,3060318349957280364977865232972,77103986340849304360926141043612717646,3367345621852282965716307153487,1393945465239438608211083006469176323641941,285334240503053923020870231,28883270503974387380156560709915225,2416739461273719756106645017178,3763492480381408725488492253787,3109780340941191465814249509468,22717170333585490824875045145940573,3763492480381300654490599133790,111947453023,113021063776,3763492480381408776077034000993,374776154674522877107835491,3070166259093691429063660081764,33650104151658132509287,2476177510334501825987165655656,114094019177,113020539498,110873252459,24015403004543193405159708329284204,24015403004543193405155310282773101,25151356598887265412911167240442478,372366714822651027402134127,309522645737434884140307056,4209129124560900398920001327729,3000909317625070300434263118450,116241764979,34831632655246777520757,3451274724721270553205731682835698885777132810054661741970726639800953,3050424501049698372594478256764,111949288061,2416744296976998197031158059646,3070233959382329738058779628159,374784271350003903954096769,189424401348636873194902144500269453959,680645824944624516937202231289189549871760,70456386216624325530816945786311742100,9317956058027188911068416241286539404453251273538647954072,32470161148251430589082,379620269776376397172642460,37192743583977506771614,275668146031837441188991648,696981374102783361978372380764608531010210,114096771747,23909826915584906826405,33649779844097590301351,36601258895891119215273,26861378024972473799339,23909718829193849737901,34684040540910610682543,33059484033738884518577,2476113429001218344082526769842,32321614270791040504500,696981373615698460698393135481845781009078,3763492480381300700669818606263,37191554706249824998073,37486702611429177889467,459410703171527897864082109,22717170333583424789525594193957566,270826834600862953365213887,304684728561435138729611968,374785156793719442012574402,6277847115115976994405255962775947240762751960172370760387,28558900523671824005096054224491204,468280382616925646485327670351186534470342,6277862084547166471115749510970387669017668302269083194056,6277820174524876162076278207600620837830677684345254089417,6277862084181568032548976793132895446710381816242353640138,6277820180006622480900506057081371805443642241344481432267,766338759927656110901463569636006977478705676901323468,766340952180112107255840875163256051903235160800137933,766331816768990064801486087468254394655348599032812238,766335470523056172128451929638745004428754232512778959,766329624471954365426126446243020869657798547442930384,6277847116212326267981001339474200396833843592476016677585,766340585778863062844587718183690911201778212390474450,51428123608937181799329835780386271005164242150944195606385363,6277790242971700486103697532022166173971674626347110404821,51428123564036928051109697810976617885208936975238577303491286,421299188653429301710212413940991250669472365576426064772445672151,421299188530865579959871204843778443160754948608206189437322695384,6277847115115976994418549135447021049279496908230827610842,3763492480381408751883483222748,3644650234838908650420291539678,32174472690159508329183,30108185147923100734176,32173968282603196322529,32174472685761461818082,27451601799733551108835,34535655966782998516452,26861594246142497985253,34535439789602838221542,27451890065298370400999,34535655962384952005352,29517817271173190390505,31584104809011551474410,30107896891158669955819,309522645737445879256584940,340930363831959589640278765,336094069753274360757031662,336094070185633119124132591,423142632894712303955415792,51428123617915551732846566925838263274370420073550802815193842,308303831273901293110203123,406213243949297436000260852,324003336069786156507730677,372364058473490014717514486,2971186666981249111185874326263,3763492480381408787059264885496,3109856503562975099229216084729,67796956609947007405797159546214552314,615297653276973453119082750339033361289982,696981374102595161235098419262847787504383,493256788495342665231176448,493257378863210619048628993,4278463445251997265129083441922,4090272371908672979719595070214,115168219913,4248692427096181505826641580811,4248709354123799555275068379917,4248752881947676631531862561551,4129886453165805148516367045393,4129915476241102157048018440979,113023030036,116242486037,104430539542,475112864947218479671546648,475123491568991181428036378,106578023195,106579530524,109799379741,109799248670,109798920991,109798986528,766333278270649176434343222809967954932765221360407329,766333278270649176434343222800296548375848187962757922,766333278270649176434343222783371586901243379516871459,766333278270649176434343222819639361489682254758056740,766333278270649176434343222774908220593992699830702885,766333278270649176434343222793042993458160412914520870,766333278270649176434343222795460845097389671263933223,766333278270649176434343222829310768046599288155706152,766333278270649176434343222774908220593992699830571817,766333278270649176434343222785789438540472637866283818,766333278270649176434343222774908220594049880878388011,766333278270649176434343222774908220593994905296999212,6277802215593158053350139681288968047752061819982265094957,6277802215593158053350139681447424372780590495173647962926,6277802217054927375853986803901091210400791393343846126383,6277802215593158096913594293809615456581274244715721429808,766340586224883411332259619645674623831506460750025521,6277802215593158053350139681150318763352099229193294320434,6277802215593158053350140006045206193721581626920207815475,766333278270649176434343222774908220594087264273732404,766338393972427414977882314118425549406976976851211061,6277856096043538398255517841844291713122874458860583555894,6277802215593158053350139681427617332152024410774725104439,6277802215593158053350139681229546925866363566786838532920,30255578934535570723641,34682797512225863111482,4863988760683451197,4863953572553265984,4863988756925354819,93546096573939651401799653061171314545075703157574,93546096573939650103586789143064444821662918939465,93546096573939651401661003776771351954287001244492,499313224086035353103995725,6277772272711382010133440971969242880547274459859882251089,166173459780896683451945461498086232914,766331816768990064801486087508148946702631361798116182,51428270698574628344181855346352299171152173279819891727045463,285340734711818994744169304,6277772279654005447405740473025982945063566886616624436058,2060145022143449308805405610843,2525695107773648276458404778844,37487134913011061199709,6277802215592533572590896561778419310516407151408505066334,252573927969500865507000674673435218784,3451258266460962938373844899032858168470026891479406669800881550529377,3486308759976618438091416277858,167502525477800362327216208234809529189,421296175105151900869938689972827283098774809924378930182414570343,295011698492852656843920233,302267467019820483630142315,2416735833167915194939288753004,2416739461273719753907621892975,421296577084868238466756300177709627159516608591247960804797879153,2476164203885642158507327034226,2525624985795799388758018593653,421296175105098014938213537662766767234008724448832077732053422966,308312391481982578569745271,162184964348604980624268238839980659578,264782796933714012697236348,308303831273901288814613373,268409573888093162857796478,411048357058066173695497088,166173297343346817027320409715485774721,277154422952952319775224271699651990405,309522645611320888086336390,309522645611320888891642759,277153449070441320806481346283101098890,91546620811,3060342538067312729345789694860,28272802101705035978514547094680893389468035546364084348004741060779479951,2069153403604909313644324564816465576989584,279811905220486822755186768686405522322,4129908214716200112151453111187,28485213877015359722393,102285611932,42388588039088110638547471222378470547784763151268,45611862835283537492595670952924209223801458210080817251435070527239295933,25151356591633120091309052928168894,45611862835283537713275028837612204827403430119725339692533504121678009279,766329624471954367419968439920394679013509137863447488,277153449228916991009379161167478526914,24339961177118137820708011818652612,3109856503120181183861853426629,29856974723800044570495395517993926,24989077562165678022353925388538823,4159633292952730481638818845640,680636517184281176642360187802761217315786,299846662153940440689710027,766329624471970698979738651289267111638955272317080524,392916535835196397548016589,36601709328421623698383,37192005138780329481169,2971262829455368706821523379154,23041728506159402222755218484007891,5174273840196140618334971227265175119138001876,82955899861,3060299007143878265346250642390,61149356139072222536005628373580256215,277153449228916991009307096971806905307,71783180105351551290357731702549910493,82955768798,33649959783549092664288,766334374842924756987806712668584261242670655560651746,27585225980556892053241344731943907,37783490024808610927589,309522350535433726526886886,95841588199,3060328028448395935792596390888,256317657991490438823842793,27599608148458812937195,3050424501049698372588841571309,22717170333585195676965467746669550,4040787420632753455921579234288,287759176754973586400646129,287759176754980183470412786,421299791034546477982424254779053866603906977543671025537809028083,37045314008291889779701,766334374396828171292239268851723836378184747204908022,2069121502376488532262019579972065099387895,696981374102783328122250460749541778822143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 273946694912749635698980185685601549237292729176336976842521968317274359549269181747242367708573033892617428067334422689770923258175581924520831564986353074433824862841673159451362794332640980015953557453996417621827924939368993509611464352432679451347356932217336978095446490104883098943007771932077903669941100443121117534128147819963166094248303363373670856104211635861927051661575269089604638745102667611641947332827366324677307314726561966230298934887701087267143035958686339394966250512517269019331189696068092722427548197262083215182258252988263625589663374287694649666868761825131185387162015286281024135571609064895280234272424342920924513896977136330623654192579785558027027410527243091174349349655233812672778638389792992212771201903669532038075298769673715861429296128893130346032764144386829266938477186898137166400766482656791282995065253039579868128491803556773120915393006562114860789277087003390784359845839662483945379514300555734884127325793990710170448470319275964047779408334111115456289439619378540753316488527436573247521919666755669076116801577043806980685038843441101117063067635035003418377224604111709628013001986078025945719349216645377352783549020852720071996164755972272635436752913097539190180169483785515637166903816245370221866115269612848777995881766706671156801260912649889945782382325383326567312205944671056873025931076536765398829394399768355861475738563709960853398700400990489534227343073129550180658435599861753399157996509785484109950455206123764501296313184713916731749963205590252988956423863195262272619096615076603020721636565620295449441341045709573795453307649088071712685972058864488122762663113156159284688822339959288835000515766683378495160669474300488253280694816936042231636285272084528885970329666410344259084460943390162351239915557018096905230003897128160162265666179653332376550240763976870010119364315518885532439725893816880544793333471867721155692316428745290479194404217335016691774351373796833128042432897561481994530547351029168487227600509496491311349033412404606835370732100277661302885263412048536269457623865527152240185275191874515481849118746008567432608811509469925593103998942569425030376598357339662267527842369983436794655648966915625988573252426167787845036450198176763668550436170280198632658330080511778559888552892280436316285332459071135316798930312442806844866359261026760968304729085078543800182209878743654966565211990337742011058396406887059672929740207759125535446628147516823851195276700177628374247051047685770460288291091468376543010503103704626525723597065264838407968620758402896976368667882936905980075899233423789623800065270456647682752085725094237014619771833940940493871566952810830314243934997430820787010066700147056789445939239024685594978318735339310881758831689627857514820739988686547308067339505615881691633010857009438362923765469858317218547548829510210059662217677283453730587336638898983815146503488333110650998764151694577516100942359625559953142969715941767900680506998671160834496178971516621269148267704254512603248035703897948851640791442658757347095656283101405532738157068765491542113136297424241720981928126118007148340023589745248480587521030652171849936183985452885867566369994264987360648797630469650535526922845703019973866359642483761876127386961918661302225088362142472983496177576661026073573609526579207456106010703869522903483527813756982309555332311130578456480768344375372930899549945107457501976188536049832387578190988555448571957997535357096066336664514737568036170193097805320562892032282820145147686853190840035379666782338239838337313573470989774733768482648631990562451169856015441291898641652342185509569322908282336520813174712513039265774362397580016981584956565443837715219211716659413604520081119836868104030049876616540130353014383247486945984037861938590673911395209658697307922336451809666593378712386106716952348141614748203082795369433938047407089639072053678121856063770291763925268025786860335400590)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3451274722712230142074925333057520929210454169786172738672201378468864,307094757591989314265682947,51427510458053468660871743889357796076216331413278398882944007,256315592694814884812985354,34831632655242214118412,277154422952952319775224271699652514831,35126023839124121130002,32764840562511371801620,309522645611320887280112661,3109856503562993133419739550750,10225193418219527299371861103900852836386578946086748230706,28042438110221288936504,3549179592655148090,3451292826677520933017243735841288694659267649408483263922516402279486,27156489905753658496065,680641837260320210849177688211651086849092,227305653569584767202825289,3451284597949432672167421751869794014220351423687704655073447544525901,2535609511666448367960056042574,4248723863004630468084084708431,30830530399283172473986774311244880,373576969978889226459944018,696981373615926269470915442552304879703125,3451261559077653250958860498245363196342397074553155754600195578303574,3763492480381156550297638573143,337305357765055501694080088,67797605706495997293460516603259196505,421300393881497394038185732728036308754253329586862969854217851997,2337464144601255746696218023006,51427829339860685889915025418307909662916186888201342402073701,6277865076971099660530369124368132240630242213955445363814,22067737067318784428360186361943143,2416720116099134423836301366376,3060342538067312797528396534889,85080734113695610434880810926969328747,276876482852898333780481132,2535592586705766442870347633773,3836152894397205858900489783390719197829010542,24015403004543931401038843736167535,2357324384901914691888170341488,123626479682905264308842688850356737138,94766929012,3050424501049752422387882267765,696981373615817302942164531988236096935031,3060338901548675894280029443193,22068053988432650514704654406128762,20690514167402745472228194331530363,301058541308287839143498877,766340585778863064838429711861064720557488802810991743,34093618750726335108228,220049882736481432115582085,3892234614885201898028365321351,51428123608940470177888595766208644437506560994869592856630410,4143813095423579275,3050424501049698372593137063053,24988522910625383073479552463049870,309522645611314290210870415,766329624471954363432284452565647060302087957022413968,24989077562165678022353925388407953,2535534551182010448260486435986,309521760167550372834743444,2069153403604909319688953662889611450520725,304682366206947704148235415,188758245887610907264672341348112569498,421299188677964199795479076256466160456278877261118979080534791328,3451279659226024738262492214726985863276143551208020558414361576510628,555407955725550533873889756378362844353702,6277847119135507948604395420866702348012590818679929607336,25556767106472755577960190534161577,20365421138231644363140675460994220,421295170768862257244504571652892722400490024787945383641207444658,421295170768787426168153088250194022446927405549457934259776820404,6277862084547166471111759311855285211247416628000339170485,24340010752750362402902629859857591,23203690676168195185877944975692985,51428270734498338634436829169438352396196185934780774287840447,4129890079943263992403891164352,2535609513438380730910772794561,51428270746470229296649253978165158083908302169738346998174915,374785156793719442013099205,6277865081720980041748822850718824559106353345344689837254,6277847120962206589292478036967209836708566554769200420043,3070240004454149668973682398412,24989166711981803550128392893142223,24339485793635942417321298967958736,24339485792427016597706669793252561,308304569161698432016258259,15416493386689754228425211498796246,231611788816937753890343795236589465827231414679486529866836054324548958328026,2822633862414487352197232596188,20284568800803837126079475362960607,6277820180006622497234059669286418051685623398069355582688,224882634734066326877934817,299847252287594820502066402,3773352469772257303688146195683,309522645683402684265075942,3050435381382074904257051628868,309522350535497504375313746,766340585778863060184427895235787970835493343881762158,51428221706615113840525666594950083903921380666251172348073329,6277772272711649662637948642832272748419836531640508519812,7367990149743351173,6277772272711381944794574225183624985093240228693737903495,295012731564519988636259720,2535609513438380704522493203849,2416735833167915194939288622474,421299188653489170299291448163558067043824284676142736084319507852,3050406367162404153156858975629,3050387024349290319090063021454,3050387024349290319090063152528,11151712112846314364934975364545932863846323603,262368634679266714182948244,3367345621852282959114673984917,23041778062448813709110373809427862,544511608499847795289598624654777477371291,186099059372725088610732357153108661660,2535609513438380704521687897501,391706724553847431879595422,238184952586128548187149727,51428221667698613617223832684590289815695987536367954252699041,6277862089296957562233812348199534920143727332248511223203,3377203194720630711663431947684,2003805897119490486601946643012169627080103,31288416254140858668456,5174388188365004046107196731675076593772893609,302267762492004611255801258,6277862084181568048882530405337941692952362972967227790763,4413800345921787312,3351078359224915378,1897354724970185070733411947527497823976251552250051658838199712957722669645469108,3070232750013770233668269217206,3070191646535903336276329207224,170161387176995477069626962895728022972,3070166259093691409269766526397,295010370201167567222085054,299840464462251827968775616,166172485720110228386743467371007907267,51427510532884544744669961014645977498781429025704691087873477,3050435380791761079494198990278,51428123608937181799313497573745913965980984871200658704733641,309521760131528181208061386,284125314881608709078586827,24014927624686742370886763183379917,34805427028982903952681496392340942,67797524626382444011397843746247808464,3367337155682124784364033807826,6277862084912452623014524527576138628349665866979591755220,6277859091757099369325348046429569793330731631271201379798,3070196483124643542324197758424,24015373314535170207209913720804826,24989077542822274594695097619355100,27585225986602111447124855753577950,307094018911426702231246303,307088411101201899805119968,4549776740750834767195380836799654388824151521,33507541039267740267925912943695332,33832128924828120125821589575046629,33060384707474399073767,30831481242412103922122629107848680,2535609513438380711118757664233,24988770503469386293974805406062059,3451282953047452612598548248327095921667611872130478468964304366245356,58491062406781639478676247560183125487,51428270719526714478825851396267347325983641698822853256713712,1388518230496991906639430156033233550906866,2525689059306924797475139556851,3208861485036234814373688153589,233348511491954676949620215,12489468219446551586240681779738439122672031230,3763488852275532122114085492223]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2500877055335938283954851857816730112404170943124942788503776350692069498128194149865863958939685690535072406069378167125782820863288753908052903548930435234951941276646640747124308196848690976089138502457078391758726926686859668413303260900842714681799072287471482625728090589963473863950656951612389001783269177315407598067349316826360688520076272150068549528061592764655513491391806308871290255666438366252073738900470170001058830708629967585252179798588961468156745958904945384578410645456788471260172340134318688066686068304243502307211834436765874443695855576623633050828302718545863243877991850486590368923015370850316354378481161620773163297671660490185605113334133805295011671159235724722056497897392922669490386167045870649575967531871036471921783072883100271567667575636842269519976866382925079313883452785691417759399452877947483449711382088093151741315513633604904090571395347141451944899482555149941958835586364980002265010427773072721229409319222457123657424658442397197895466398546631407074739176267961179014328698335461031569173333651105298573691013223624635178810929428771479137573418072599933390789033338061263030709206022248872167233757771521934281573972614219217608506705046514238396333862887742282299491872006977613273630005475989492424195122978387066254693902557197937118675821234025629226382089837920951079783940708846090957626919140936391810195042537267250524158060012563808175142835352145498407410679387526751255341976372575634643934475526255215664677099430290048547489095760773460197581839822530440902168476846224588502499409448410123356516595109865238837481958305364561679175027023454542392790054437686371011189865830991383049724127415683969049940239300674599632603681895722980199993690361587841595604464419598002723613022469092547843998981095900370432712363555967149942244700349202023645086722326519948449231487157456290045746076462155948718590826428193223495039980789467200352022039827974566000857708543473499040802857954759056490645670207415681227318737264447783498324933885345635145642005943656344151431800926489804286411865000485661852124942668855689637317468459021320582746664535980384590338411870639651940814656446199353136976085301709653967099235283260089609452020432691045598826782842897031105643271291131457305162395822137963222044635578020481905857090250187095784901740273932047659726751982002394730796856127533846706264082459631983723146834674401098192990596284902714997641780220219292671664591815235584640216963646522298365121299871508949662807612553965934464912263060559284314711178025526814351435761110151446811269651267282081701597345218444148852871895363236083608868499612391139223596843150494613885553711568471383527535173318050975010746980522885545123471481241074867411276996157227187771675689085079965430292730540428418889458774903157394231582908651835227659678759722133934270900085120267411645547028930408999113642025028042786660371971320540437162678833285812400182231889963443532676875250728143947741702148421736150239392724995564350874520045498541250158967838783306540623296582398511284155931158634610694807173100525782950808709329127891979610948125088870835376632045430600392031030439764113909616563952835193362175409857392524621893364562136213459559412603241493205998171752236322326817870793794171758485529536156647829670933344864264698223702892567785754712081892955355533035643367672921909349415457036322511461351864178560448440159292384148610288017483474868564870659300283057657695577813099477292394788117003938836696085380271774821029717959594134323377106246527854456223695290)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24339961177119318538453712347698689,22717170333585490806856248589948418,251485055405562098671293958,22717170333583424771511195684869647,555392667169343382335576779598782557099537,35422018535405181605395,3050406367162404153155515979284,61149356139072222536005628373580420635,64475022316581490175499675575278933532,39881383658228796870685496806610441758,3060255481682175350000681489951,2535592580064181927614629713441,35126834603619243169314,6277859090295240920071268638255595000794304382347068216867,6277772272711381944788592293554400790631764617977450632740,308303831273890294772241957,379621155166037737070302758,372357417537512892522468903,309522645611327484350404136,309522645611279105838257705,459410703171527889005483564,372367600176287969400624688,308311652801468337530279474,6277847119135106475287167667442497787404127003947626829367,251485055405562098671162936,2971186666095715317053902722617,3525789856442185959491767670330,3109852876490368361153159927355,2525696320241621097392370751036,6277865077701850598978536403902357059156651855507127965245,421295170768787426533751554042213170677879174752393588107687925312,4090276000014495575089557378626,3050424504739029172934121657924,3050387024349236258299932612165,8600633083084024112648552952436294,23122858178429835316226752189699655,19797969280835568923860868998010440,33831970449157917228006705197618761,33832327020622881016240913838642762,23041778062452503310179474363815500,10385831800987052239343518724789837,15091123008167146522075523541243470,25070296340730316931745904729921106,10142205168611741242949953351456339,252582202588480234453816423091140695636,83086161774936595842370646887915394645,85080734143368688774363780433075672662,85080734083947566003203784101304637015,85080734004719403193737504735049455192,252582202588486279082914496237014226521,85080734083962073113039159651401111130,57163132643667681455728475384666265179,83085512351595613066579389929799947868,169496854308714830139764693340192052829,500954137036049498684588010755249750546014,555392668548685893131951695983097139041887,1248192555934793988723529972610682611881254232887858784,5567854350010197447826619989370631008764826441660256012127069379171937,28042438110216990332514,162184639830035606014420612500206327396,2416744297419774144188359546475,51427755765107120416298552394224473068529563988174555195545196,6277859090295240920071268638255630060528643154864570799729,28272842538332621273810881108715440419653536797146010832114992545977505394,3451291179766721141664120505557224992712067260154217345977449538557557,2416735833167915199338140571254,421299992220591012581586271638855811139982076085367643867636995704,6277859090295017896269113477356702765190591892799339009657,2505820363166608626792581731962,2060180080992452322434877003389,281713808976379604833343103,204719610611981313057817560680578193024,307104350925728376260302466,3451241810410783714470585665920325166247264310614934024165730924009092,51428221703620862361043976582824114744309050715450161847244421,309521759915322405422929542,430393531643407235837728392,19797890041790804217986280237176459,34536502762275232355980,421296577084868238466756300177709627189238049866473619064949216910,2416740668871193653455987447439,1065605694123323202886403400936096342299163153603368595,3451274722712230145069177436960073841737562783320443427140997466723990,3080127808732633588212000036503,2525695107773648283055474546328,51428221658717320546584407745961681671154869705342624300177050,2535609505025620470633995998875,37783489987422799664798,421300393881530322401316390928933685584121541402356489421184734880,299849025319003227543574177,421297380308631209180920221355596067734852196612281761145792927396,421300393734362845010452144430186091762578814268914882242451248812,460619185008155899154175661,30911541116865416832086569659438766,23041778062448813961316353404704431,3050356800170584100455439963824,3763488851832612035582506210994,24340129601038762897482166049314483,61151628056158386069895997406646703796,170161711735163216163064005906252863158,64474454409112587928727811650118031032,231612341010568679871336099676036930516684362137474126025764414529682965173966,2535609505025620475032310945488,11374746772795896296743286483094349904542635731,696981374102545613409348063619647491839701,1238011374025863440584814302939,309522350535486500937537245,3763492480381246611295070230238,3763488851832612105955277444831,24339485790008722218605243905119968,309522645737445878182713058,421299188408250972741156921963934759764730203153958331772862109411,468285033373239776586210792628156408993509,631635859755516942799583328910709858899686,309522645737434879845340903,20771713137712515982387503269484266,20771713137710154799146068446353135,32322569069099636365040,307100807313368986607195889,275666374063410497268651762,275668145167014355499390707,33832128924828120053757395245602548,20203696714369596246749858442811127,423142632894712304760723192,36541644760454203884309822994275114602099519559433,22717170354137377494408116401018634,3050356800613450073411470661388,3050424501049698372592063321870,20122061929921252018739046788339472,2535534550886916610472092866321,2535607095586705494845100037907,231611788709061763308578375507537864829406495199002602365315725905555698390805,421300393955117050414812274766967388628381825047333495742571386652,85080734143383198392956350007671035680,279811905220486822755186775288039216931,61151384419650298246720488980674385704,3451282953449015469192557075749276494240283538265195901335611338823468,2337496788550188630651542083373,296215310965552139463989078,82955966295,2535609512109170225729085282184,3451289531047282307109504449979637518840099121048313123882203133941654,309522350535453511024809880,615297653276973453119082750356626352838553,51428123576011376787316709819757713947475868940335405442439089,766329623133746296708895927318390552728275098261624778,3451292827280245305243214717549120944636986968365149274948684259170251,30830500685095895032000235791357900,309521760167611957567559630,309522350535468915193944015,309522645665370679878850521,51428270746471325958127804026664079828995561669506403610302429,6277859085543754749064965062542937518520020398218573879286,421294165672377008423608740839630542344788353775906777131838183423]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 427738513158824285367938581363885342248597856707150105281021483926208539100995021958745828371262866339246959032112034781420194579887886687826212099109296297938007410082040341133141968935191441546818947882609901454942401576469226144341128879759019317408695254789681623194976155506817903197434987562388422139197843120649815113774052709404721420537864372050063989608895520451701962952140045921295825177883476445342643203512430804564313265316777934341176020791239365810149625056788327186158643201261246018515918005662427840709516960385193220467919252247273365627582908128610060231840717494255501248100453264381940978776258444747959154735426230273441612021478326574872341768453388305198947182123167471167306399661859882969476072486366519959452833791486037284110092961142194322091634495372886900239886377149214458250269449959935762949421877550933707213009634374587987405538960188332518410457925192930816731741080586838703942816188367215595504226762497263764809124576451370923969309037118145457952542890310895539287236806121697106846766311856921247567454031594734458562809136367316888281312700418959889150408619111695604843411616854804209604721109455105937894267739255315386439454433375908019600804431602167561151270261215450756453017841015845889952997643090452320444649155487904546618488352394220514465173543793880916225282282916189183704902081024686094506549795126930649615613792062778716525226295502496495271492219743356088661367711971310607048018228223882817324102233900014686531089142104058855791069340960860216096810307420448235547458053352633844352397344899699992622714847918162455557511228156048851134044950740693830976554573038441745539724637530869148399580937004980491658297450683367239835792290791796741368215565623421211265052567630186047982885454145029116546426482430834210200309100352614567291812395579067825285161564071039062006799646381300823048969214702117562831425201503509863391255530214581608309765760061371440702349991667785651604950626563085002602822893592842071422993459042686083802122963703250009379580797966370018422882933958371123327126389532387919622205554603965871372511051068138402972336742626788656732086361367895740006703141959417914652740804177648026163122070768530894470248184930520315747331468380715192784613521557903378239882713935983953665319196093660148495196509013449843696837015245446369648270025948150299071136711776873187044979706769296435373061366477354556904575441548126870175846329593966194567731605548950571772328334965906928489229021477759429220472481943297654960291008314596072490382061136867151655008875697797021886848572890503916734438000882450473088962951848631172878549758486792874810559106341743841367097192642872089187841163996322885995531080713929868479763847330907652412295356007155143272459215997838959274872353257714658921064537208546121269891416729134245492731793165131634953337954958258228411747820378690904429978423084359828353319816278970211120350517538683298663472634594222987068245291268627986790638333231317924421251460773503188818537297490164177182442925733441606012970394484248709720978988331844674415029776814392782234487144647751981750964918856669759967956071695850850971199374297954956004440485809203744688577728772307682701278559043405577057152124005602793022153326558890649488296092365709825463778678601809070438939138067212139507689157568133243995153192739716132159578124468722150509309368887076195223430362717892362473026065814742704784297422072328310046477664704622135691180755049006302)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20771713134087657849712969605027847,4288357287075164736513544493064,286548479795708716500523017,2535609505025620501427033479178,22067737067318341706502417332705291,421300394028676836376374939968168045931596665861032973607384291340,93546096573943639734507174668372902539021345200142,7133802972878182415,24015403004544226639022612706072593,24015492190628864643013307981305875,615302305899477270910535196570884424833045,51428221679674158033513251196351283334973210599428665509845015,6277859095410273534370470213181987899180624641582936528921,51428221628774438993575882240183169991705682751756931072694304,3050406366572054293003138373666,2525699946428766116524559079460,6277811196886362546246930330399688406354056611165031536677,229721881895328937474758694,186764728412490822348797029350302685226,3367314186239072009213235206187,3050406367162404153156858845229,180784176036588914245854551786995980334,29856974723800339592247008747100208,275661946304400851691804721,3050406367162458202950262364211,3451274723917556307838242188976873415421819120070858146077311591422007,9024387428850178427128082408408835087739501991895963277376,3109815400085126236027799640130,3050387024349236269293706844228,4558194811560859718,2773169452988929417928004311116,421299188408244984603127347573464666519203226583909360364839409742,34683914569881133914193,3050356800613450073412544403541,19148912316906225125729595191335000,25070177490018751505058565048178802,75109576449610175839352382375251351667,421300394028676830895743908869633359361764225264201738653885438069,284459821729836256161151891792464779384,231610242542640423864006819556108914563201776930091172391389784376355817691284,231608917191611255092793991465923268042300829245016536118855170627847705467031,6277862089296823730538037563143739181921358658002572187801,6277859094314593430185232434242595738078380628082808494234,51428221658717320546475510077143511869303389928744692990515357,421300393930573172499002684197368763518626404345955238614748010654,4326807392415580442644604932015916781889427615,3109849250008075445639591139488,3525783811222792113366019250337,22555000228333510446151441266055330,1897340247535481102544893052731614478252589116490943860663225558859880443806947521,28042221911050895464718,1393961414839543386097941599321532872497435,1393961414839523571803462895584387024263452,3774813833594152790104764050764134796186353989218730621344507079825733,2822606057120726298712267987300,3451289533458449506252401485865881747461859550849124387790383318210920,231608916935483533025499640226027068705164792415808106164965673465136061487465,231608916935483533025499640226027068661604660386736775045721459517266640116074,646734718537692028400938973793087135179743220513497071272746686827,671417286897510119033263511531447393279430079014263790260682922348,651671232209655646527403881340759187219637248626660831900499614061,640152700308407204232319097062857733684758097567225772857059350894,646734718537692028400938973793087135704689041029760092310453786991,673062791454831325075418480714004743259466994363634349086324431216,207399332594188840439986448533326880170341103204465408603315994420973473381755791614351730,671417286897510119033263511534771031245708884504772611656226085235,646734718537692028400938973796410773670964220185531927587502070132,1897340247535481102544893052731613747501770451040296045299015330491416801377491317,231608916935483533025499640226027247132904452468251853770794556310817295440246,28272572868101017215026811551028607792695105884618682361263985410114197879,231608916935483533025499640226027247198246643096590762722935725899525105326456,231608916935483533025499640226027068661604660386736775046459293242621910194554,1450496943498787678359618585429248164235633894287485961424917172233507652639974086341990422907,231608916935483533025499640226027068661593361786394475724893522057119909845372,28272572868101017215026811551028607792693726660944086013945639088003783038,183777976978065778931407231,421296175105065086209306078488990430723377674769069724202904852864,1897354724969969354953952309513816944229655413132879698866120131793850278702127498,24015492194255641885658020816918923,411048357058066157857315213,3367337155829698736953710188943,231608916935483533025499640226027068705164790874226125580448645615808810260881,24015492194255642137883793501067666,61151384419650298246720495578549459348,3451292822056396949521588759928883028164543987167496244708570345413013,1916702915783829464412121803398435084114327,152372072667166681475007561504027795311918779603355,631625222361400860412625312357990850501020,5174273821584839267129660755574919706605918621,51427927407600852570676643362756718395949458497240408909584800,15543204024750032618638642096729040931681218575237922085390727858768189668127029500327,1709784646780773366659653855012436197448104,664292329748109851069134687919590429301161,372361697218184384223156650,642511599809138600658772494793726065514923,31732093114755835894188,411052931922660649335396781,3367314185206000234111855008174,79750578218625104073432476870522038232382100094730395181062576,64474454409112587928980013229250779571,3070215825937757376390993779125,274490611761449387114373338842778409401,31879288760580645820859,169105443390635268994022012133807136606685662312198343135910635181356804964734738628811198,274490611761449387114373297056504289729,309522645611279106643564995,304685908918637764116257237,127330231001709480776328403745030807846129276083778761629659228573092406237858133613386239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 851527895001537386714178384814541544964828084424969890101387714654676393379874579496016806266859100545395893141748380336592612576620306250897663958895942840832349605515147301507313511386891176280573038939219076266042619337617700981313485459657493136994046690222271166043611923283836042868127958131998455026749903150594127695694014083908429991170454226392606198601163181593462226797694674284021167165797706796926636888070826069343613092009411206367150758844908300637092161119368988202361490321274618108107470780452333338070294686810708842316154834124932288045499082722030741583876678137649350869201151157480957204181438506719106926771917059819173863974287754224883459716599148874097775872344749805673767873039716523956618017956538687202841651001042801383503166874472807608438477915078970182068215858070563254301172421967265222916248157311376638868710486654686443733373580829620210534859088912508903996852182860289244985053847390514872371808066200971446841145618051672265317409558410263830015661880357988197407048795082631634359033187953168464680753854840267209326143063905989566422496402392178187430819289477263855335303990630146822063198739388776152988288101100184306512994913275396423385275982406842669226035164130922246341110477920320312982271891018593654238425302543274327010540220105917940136153114143955263562455293019701761187115719484173448323710076367564511078927965995883436250723126910730704500438009011867681505078859093522274843556586482561851912881954311264352069872680808392211834787416296828990522493380170629089921773316285147074932543482104797701406649902577917973290783807555213784053703516008118080421390954091234639302032369658872389627242137506246057193500703532089127938815823962891338333273745663532619090274174794556485837544769548361445838398771607593367984366029846745471895237164759110735610297528860580883934418846534419460272222580435005429538095571155799789933811236508568149592186483887425432353116280628696001172326831611948360742693249778982979300282810700712271439945478756334726011330659926774054636466636026386748940838237269758216897764284478267420828717027428734790635476543756993814892937555068660178192593659003205322943379667300774718355852090967759599687373943001904796355731242321266941988496345661505340696444235161595590842832380897470077652406104998461253231554315898686872564999494419004057757298295579015243675432299673282856339013705356150949546794908615347230944424970920165221002173044916856785305051885290982651009258390241926357956076905079263389072440342833746866042599285442986603523905985173086596175108259186590539764653753574422488746098753811979667898015029377100225886477462734152449610661947673711953997068068914489596457792992197103096975898298184061950534789876461824491201146008232115195964428052689756409801767087349186098871503555450716664339057705221206536851627993956281672364348548532118677294168743777966429465680896678311517025947778170026779726562903337291235215348043444734287442857829505035021545114218278668967567936235633393941367520915812199510099245808669142299558874733609058233656103294195472500460875671697808852168232916130332814621976793284955114602807039435616768423191977800892942018726462169843369453562741541138255805206282668215780831661981)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10385831793732464285973217432345092,83086648671658894245569278919528192518,1851221156783989188807646457891859437591062,3451292822056396949521588759928890338918738681651711442575784133171739,3451292822056396949521588759901658444725466503177727821597828021393948,75109576449606548619117637523169548830,1897368297006331097726947124973398563953180254754107618741224242840778896734853748,11062411053626450785311927541884719139659225726,10385831759876343176705040727317126,631603954388920033909855359428586725710471,28558900509164714169729298610035337,15543011307810661192051056102589848450889303367551319003414998553774040305219889175213,2535602251470738818253305191091,2535602251470738818253036755636,3451256620956650816457265181748838834889553833767078175839646267644601,10385831793732464285971018409089805,231608916935483533025499640226027157989818007384148419281895325608615803558670,10385831787687244820025515302492945,51428270743471957304855355501654072216839092132562220805430061,51428270743471957304855361484316204920964580918338768350387011,2075225851473662839512342325400422596042355945722775484773207444256294865069448018,1897368296122853625692138963508581453920504536577643787416988153451689481604078542,29856974723800044570495393638947791,615297650275176848706106083721024866917328,85080734054256347578266549797810117589,671417286897510119033263511534771274703953609031982552138143144918,24016680558663735917603404225485783,15543241092695360830908528147289844589289740475367670545287674259938475929478326295528,127330231031348635792739497656500872119727743076972283431852740428072357003681549205281769,84491104231901207723551735619584090240865504269480871400556133952211182519662631067198836254375189503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1762725455910239126609635482259968856587133151309308677188482241858797031712920269067912148432986348654473568338065342664479595201191982776534005342660594346645878047743874508237897720110963123965685943575666725008596541805194937119382250887108212717919403629773768751250980193396645043303592066567917180748255160024275986975623705030688479417256790524272515898127707675843018945069796124488452006460140104303579398360651589173838697556864781860793414877055699512137549848751554273714347620108533059554844233122831665970368750250206697939554452952445072767734038167558671286252031837760621685953223874306166680605422714589051776552560467476603323209716814851269007332647193112860296148120193395147353057695280731516544449679808785056934273707458162528325200512858017006676082164228766035575795853584133423205350702165884571009283112259729242436184835840664863692508331126937994658021691692858393871534826839064342301002691249430146578276718647804368698071559276516249093232255412649878961188713236454167980953746113177230583058501726529595548265361776048138893547347422105154125274520543190520362544441548710417560448323990389846116528986761814340424487413967441149823685746889066103467901046918403298165671414182434223855918453845632468595107931282422395554376791994236618705581822555147024461799562685255978433151354312044042808938301568993859348342712844912033776181785895803808405250093675053293901144247013336556208676706268030473257868313805746168242836010118293847518409757396915643217781693719465959167781196990449286468394858628796709190488454833519252777052087166685051787574213548800580421810912689435827091839861600576453707306325622760356678369804463064116457341588578469244108945265228701015601066513419238929341102015370174200006056827504979406269039476384992948803338538407694643134639605847973396272112175380135842080278559379701528593208473138735651198000702139010524844407943180685798097041280887270351339410939568386869988443469307572832329362615569719591597111391112082899523335666484832786986759176579553035342851754640654039976912009891364679256813759558890734114572452317188501051604529007829349655134843165784455717506223930864755933506133941691828949803525953238462936985546635111418698605144963523915599684696277967944421052212256372465592783556227818377002222717429042436325570459404580099219998418518189860103328164630089662904145827237080939627140154119971907785752168637028512658970934222738684412040132739481077580152130252364861611033023718524816394737376372887297167988891604517879661613447462208476149356304316234714556393750104681577386507046620191517621263340736325985023472768518167953731173741836136232933062956228966039868667768993250738667809918105135381145822519655393539848273485989374522882020855150103311309576666260677076555252403659084470002641249430231020423512469373545563234332279510169065790852781165298926680105889754880655748278680445134)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421300393930534258189648865475797084151460887379385566130110110741,26861197685253102410961,615299647443525319996192575471843457670360,680645825918229661659851106907545137880283,46773628212513748399704158986458145880950144900317,22717170333583424789534391629159647,680629206268005461438967480009560704195817,299836036667074845833731306,475120244689819433395428592,304671740017590956570483953,1383056423088063537853840980988354315984124,231611678348528310055914922813646507048099978496559857513547019264418504416577,92082409278439760874692137820824858097656070446405,1897340247535481102544893052731613746475772819754143545135909290756888883368238453,3451241805188161510844733075450363298853701099417999353595353157770614,2466209908982101217058854051191,28272788618438281876061007636615237647608418485145388308610292516922498431,24015492136224988880823779756383617,10385831793732464303987615941827970,3525793483219698919139366247812,28559841361730819590242289916091781,75109576449610175839352366977792908678,30830530399284500387288126004829575,252571818856393613757007678943158771084,4107749086650342798,309521760167611957566512527,275662536672268804435385744,28272990839433260548843886269602750268359012478970981236341030336131407251,275657519067782373536701844,15543241089980048176168797781663770779479482532616883207375603155474873083936983915931,25317301342064067436521783268228378927043591699763843823646971975216380356930012650908,85080733895780679736624040538289249698,1535532163401129720856393534760135969643940,28272707718851020802488140779258815190996886925323955368603024640879533478,162183666145628870042725544627421126056,1393966071762472626119487303478420899208628,51428123614923492773489721298663894503675242495732391527488950,24016007119282217096781269425495479,25151356648452781277227803432656312,51427510544857166514605549865127706793725083097208395425291707,28485213949601381162429,24014927634359034425562530167954878,25475944474770040463735069931806143,2535602251470702789456017792471,231610242488669518883945179356807341539511360936137603822932911234898486795741,1043086268001597133991674664386583652972833651155043372332052872254847434853493021674339868157,23139541433379843894480055019651426249336005775400875811768317145117083422899588964415679001985318707704754535071301383691775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 57950358972658507908271873048894668840927615703074060259912590197397399205745503759658248617520968422447623428847788701314906416188754081321029304575378398324400992194956056531594822859449051026836560772416907902232569261218133309521153524371653686788613010688641993668799155765357704041465749942362748247288815254477760423831853669232813776477005602365801312905762369928425101136062978856529700466430605942108370966910243950964259050504079654484620734123544635109017271962487267560471026559168573391114961275911205573780658965024994132065367952773002171409003727631307105512177670400452753355459607570412082941335879504810785697414860721428141740800053430244232382334617823950322533852864248685330242977079218138303060835042517751018456250410207529406472973160912343142551268536079486114078884108667379239973765017041756117107096016153445842526840786470358189976555796587690211374771024846539316510697307619348258373797463942543278742087504404559945332592490008121109829024383794386301915892419317801955801526541146261831181268931070237741036385534320691216068237627535473740838094215427725161566077867072694390973104378253026301784412157864495023829412162866538734756847743430975361821869171370378675402954241635149367007117020563100095853591151261412353379979277299411417283354520120785363995980473325444927546029984430503036544401922928447072476865115791904110745716694198153759841703004276852307632715466538580646530553940627848441454079941180415981644174009889195983384677942962158401743060843297403291333696197199645327278905376915169278429443835868570349913801625920522947995055557311759422221071195302756738687854148429379463124573044100223765180073294654134129780015496700198893965500553952010016106627208075248511888884138761767938761727537689622211567416340685377412086381468054557467289280396989746107670951288436509532180540497118440249667161187943297045964921847940792084572989884654377484130363320184751606800467765583942432601769177296639430973110886201023528870985829110964146384387629964375322958749737331362948639342161156352555141005328653295130222259415191968212318734726774223652268088111428593154138628816926846687784977325141369313265821404251509201911326255432044248371114030955142305676330065055628706757106887234830923771172717713710647801754526417785543534484126329085250405773712319391618154835101030948905227249270065105160724630787266217668868505359870243096374368069611066679085748571529633800225553222896316071159831126209322718720496601143688750589765030080747334144874805193963315184111036174021448121336043623014581728078986516647583211807430246476406109310150339853837900886375778155418844804173122146263167713374761731773841231057181044951981743178115544083680778717605218455032026724026415127919320856263649014789416756875017858274183028871167843794142496228702748707129411246156289493696577034928403052494569760443304473058437844852319526012182252266324515178776843711162689451466384869332837289360050449054677146248862594229068672857556293)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15543241089980048176168797379904739786077970195183261323895079545880826476775833771805,28272734678792665879387839276954021184022382926774609841666520579757219614,51427755750130015406458444704123430382807236351901941443239713,3090490886482430106997287996609909536992625939912578581846633224067525762665881378,51428123573018586809341665665409825855381219725501340865961764,3451289531047576561219492842339997671453861953073999800423050250198821,3451289534462785783914270408079608055175086177425501258904628840275750,3451289532052378717525784994766664916663342273642196768230439587323687,3451289533257582250720027701423136485919214225533849013567534213799720,766340221607699406051082750013284893623672038140845865,3451261557469807846604960849237551414065232290865303244442125122576170,372356974671531139325009707,308307963849053923833487148,372358007833314454061358893,2535609513290716706329354673966,51427657670423074255933492007246491307680532735913764934557487,2812717047605735539791866273584,18824344275869520156151146004291377,2971207226689175993126226370354,51428270755453714485776866549536510907146095861199318427803443,2931567749430542673512624135988,1267801728500530172937626361653,15416433952269241792575318232866615,10142205125085246017967721440157496,10385831759876785952599403114962745,10385831787685473950608843332296506,28272572868101017215026811551028564232563076793466015083284466642173697851,34724099332255402363421858569461564,33507134947786305012361049418702653,10142413167927111023884696581611326,28272572868101017215026811551028694910298436386013931345269610060523544383,10385831774387289934847916773252928,71786750255154611560057517348058439489,83086648671658893655237433166733811522,20642754320145906859621827653052619996823074473498295242771833957004241613571217366851,871576285513700948363704835909,51427731230209034926508990916180126449071784356585722849697607,421296175105139923132779311824721162040469066097639809848252997449,1238057313207405113260661677898,27585344862694772468870785960681292,28272572868101017215026811551028694904979658421190731899975378673626029902,28272572868101017215026811551028689465115951712544107646226239190043139919,309522645611285702908026704,166173459780906357072363864557716840273,1301324851839812090456060963316238021828438,1911606724539273262742586662755,30830500685095894941928243243949985,307089591692849011938860965,307089591692840209402732454,421297380308631209180920221365566413547887431095453181741546512296,11330020031901949560906522342714686755113836463,307100217071630416103382960,15543241089978722622982811522660829827799909421571899270997406391807553947188711038925,37192960029470453768154,2535609513289851920633771630583,231608916935483533026823875030667332327518939507808032947203662403164563218426,3525783811222792113367361429499,3451268142100071633998539784793157502463006325576867420672796253921276,286550102550648480237821949,85080734083975371001907028593015398398,299846662153940440689713151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 178621707943868191256280856674831563053832798037089204345398271256184834907101694922098695478129413899024878889993846290498812167383382193515420909924916533102644614339620906915663603539834307252545326371801261590523474456949880679155862516172910722151118899270110156610309384327524735498325662514203802614736756750499097492389089095052835075623603305893241797697805982950938884843393155103444591703345753649270289718269493392837064805066271820803667636437662528688037881989468583492815571981876415936618877393217561122148184171103280716633000435950022444573951957749042727028840958471374837134422881817783888138252128776508432943678424249774255833044688786512635853396279682565739265895690344726787683656001633482007305468142027424725810236689867357826768536659704668600154837665933358847717817728391496520089834808086962777697764612659367347148856047529394306584229781806820077929434495705372630247849507288073554124827244198850760012456678202750807189812739316369515608068227702590269589007871573042007208003068276091906923832285051671495375348193567528970960763749699691563433097594027504848544610841414585949304581616484169291340452300957350646709211450499692932946780412099554362220591779112738101480455670938132182974407176321398952234197868220676282031973884745670200864879075370632340639962050563114536367053009945427464331029508228545856368622698347426674961103405487688421724258837572661731218834758934250911580562402203989560485740231599195946066682791044858954868971471166397054406326207625144807177148145684678587078278066806637033628518265691144546441859728993294721984316741449871870984993809215271238884773989869011683936910792575784802759637036283934032702160007201816092080301583968176514401940032327875073483123513734977792782973543184367892427771961314502934112482130156074595425251867514386057300626484131421061690259634138633532048122775467746689721464935585118334269962048968905271025428342386449412021867431087200568100378082368900944935133566178609441693956840839661774228936782053522175669481832068316642497820844109351757916339608180833057232754211396350280359966077225564608609527811220122770876714808964267140165960497100568913374257410740566338396042013329313724232823521026257711758881020676413611241963882936004673799617736739554420829074346764153315445334211611867269088322414096519489429693895348553492530809520675759631845376526694452325540728349984005477258155474564989727965293989496973048789524837210838241597576634531486701597165223287755522134835639130417756580708567188493671848193783971587510363341354166370125184371362903841912449237580246703489398931709023395203682456935832562748040516754251244353551032799787705661859602510679184305438445605952324104594175608393078278361569689948047957990637796240572953476414626532902287929504548238388311487969246604877869261440070686496522184199076118424005806173362424589044936006982986173119216342687647056748415649286182651216569705134097599649488023642308021909674842887342515132649650175942586115193690561446361773767789685)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1267801731894731082500184088577,3451291179967588421155257522767036781824684095119984089106976953245732,25070296340731054747410672606912642,421296175105098014938570442159365330749617267056509761367000916105,309522350535431527503634585,3109852884902137712962876285090,309522645665322302977319077,64474454409112587928980013229250322618,229721881895267338248495291,766338759124829279101170438068865776793162496051421444,90623271601752383248664196927726445226034264842521,299840463885652536126120242,22717259503954093552173531802116423,51428270698574627496693644782946421165407975957186397600653645,2535602251470702813645273604514,421294165672377008426017482689834849777459497422638458129982857661,1285060426521840917223159052494453521686979,766334374396877174611531875592935305258864030105117124,26860891440478441218502,220050178064550389114773959,220049882916645209225077192,10142205174656370341023099225153994,180784176036588914836150370941794525644,15543218849757393764902029712453776559263012565101621297625180998667553996551563944402,1633520199447706013517081619089621057970644,1633520203991243092319847142150470298935767,166173459780896683451999504693614682584,224887063646008479694758362,309521760131525973862293980,51428123608936085672976603057454033383008412145810625059004893,3367348036162021218834153349598,147559724025512351499067132704340124128,3367308141019678094922330579426,51428123608937181799204601234642686146632949358075367008412133,6277862078699108013643180043953475747879263720135151493610,270825063785559854794875371,270824768637654675441983980,270826834672990930912223725,1633476332651858685976300285975516305859054,24340010752750362258767647353643504,81756933848534357692519516704634184180,421300393930582148675300935394980486609366865205656229030065512949,275661947133071982442357238,2466199027173480712359175758332,15416473547005324375427447540621823]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5748248122948368997759585740487406568536931870307825686663920141136241893074297927626465435031065102923565495447504526807163483981610949739140352330920663364425889485630951923093669925926482786752713993434400554697395568666582723827719898589083285622935657364138178360672961051786630154456754355206945638072010144922102832086173191215928068932481347079720255282528151004925231419226459609499173770031003743996459600484845203511072346643749570239441611179873875647039421811054078255867855338030164603928575479809835483613423036448812295664056115427406323744850851266603738914845674133226330682475384109193345929605408876949107936989541261701142170657157205166916662383999107743879073448932744111284226604912768910450814410112567208988006237871380059488597550221550522028948461348099099451352131205823425734832004220364190319944139422910341274281536611577326738412049802481004361575828573509699056281238718023498590808515272029526890119082327809640049002591780620454220653983331538732162076052166391889293279809852665819529687978287717765435066663789415179706312079205047064029064305465647699156465258154345309478517578786483383158781705417142197753516923710575747595541476044092052621958692388625729940292575760631836427332648063882051730289842156848505305144416625109226713569069543675631273133433969552867499280630504933106982168686808400812528952496025387384502794247388684329013186572245274322437246169626473972723091973552334939782294088997781481786972178720096268356542695760296191294761769195839985017996387348768871915368681148305776279081842280559629676212864856485389912208012309271838976529004739316832460460774760151350491996894812282158311335019309632416490652944530201716262974099738898369825186289442636312363975411771631898883764557642576756011509996533505901973795818486539909173920537145301713326491127760208530750239625607986382094150101428040695869898619199812383008610407266474307775900830749994393763859278973076154096520163848533232215011617977805876897640629836473832494338481775690224838551051487292810805298771796689426721260502704372200515883243295316068159191177824980821109222825385088664935023745010253196679771835214383920362403946280115427791239174139287666410645621213902364956429973532710367288558507596422343678522387668878651810859082703977385619717248286860648060579773136633414554579117633942396568494783877315225571682248819316149258595393329097582078138049370615157502299122514640549878896434047561432648217316986128566731651819267066327721624541564259627028951851396464008946237361225778502271469688853549977227631457348114481206788238346064883448093029030961544167595179783148564943653647238028162516268502312842880010877838808799544800640447685014051464493589441786760154228782617534479824183044043727085997308174867401065735034405351825514460131909244538375512092763397344577511021402485449602016002615063167832278082291906549654720228229704542458209201811194744190448933345041334902321425837171744459588506478641044739330731721319764545047281665550314500255023367495554396103592352510806714059942303001020059458636208047755971454761139299437588662036125665492986)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [270826244305052601908142593,1897340247535481102544893052731609361970975165909332021376508514547094463235367430,1633456394231971438302258719233631272575495,1238062155109366094078000538121,24340010752750362510993420037792266,183777976041308259002786315,1393924860663931845608775080515943437476364,25070019022813980751505098938032655,421299992220591012581586260749155049984229663439814976824796946961,6277772272711381944788592536923501739382755984895568781847,766335835898378377940737490018694057270199094713688605,309522645340992756230627871,37783526007417282208289,51428270668639785986886168070164309585478951488016401430389287,309522350535479910310224428,4558181610442859054,51428221688653258717837763411198373814587587353452983106839094,277149067753019218712570960580185465408,1499385806930815344430061308920893738064464283192053070186020401096909239030417068156946424386,24340010715273661994849125444526660,3090490886482430106997287947552088910786208065626557012391380520261078358759252561,14006555826428095419675884380261923514299490902,307104350853677382781936230,10385831787681637027841510403777149,3451292827079255402162103566258782504787460875353639964106099052683923,2188929476283169613557740905108,2535602258554342583554009768598,23041728506160583048569716004266717,898017131905344045418068677624732046513154494282474214,421300394028676829067484047214999809715874215080434919671916831463,28272572868101017313274164791205740758545429124854033309652517515409924933,51428270755446406977590210705960885643533607077747074867831625,231612119831126724230932336673544656956150768990882890638548648328211918136161,3451289535065510242944304128074600596685042404975175402608188233524075,3451241805188112453025934995138672449148719056172716178257871696208803,167502525319324692124102191981284434854,28272963881132700655401552263154982889042489787761927404233153314884068267,379619974628471217819820972,1350402616338675437877422097699664854393776,3763492480381300689687587726257,1897340247535481102544893052731609361970975161921161256191273255745498548363469746,23041778061239887655308564011525044,22717170333585490824870647099401142,3080108465919231488579311444923,680604615468953804501072456292040583095229,51428221706616209966753666101853668771915456530767883413660607,51428270755454080485775846882282857075894467210601454403232705,10385831787685473950613242184115138,51428123614922396379609225260755881810756710513839575315424195,4192877697313369798442044583406053809145455560,6964503905428930041072245627343455368264787782541391700943,27585225986601521151314490605478874,421300394028676836376374939964180199615640446828976865454182015964,4103816290599479792122311665905454913493279709,51428270743479266195715444221122176474119600654692758699549662,1557258402944038161592417555971553962435552,1267801728500530170732697527266,128620753207340805412839218417745091397708449588199,20284727257128865654763462301918188,421300394028679829532174377343363298838699080686209883303494722542,5040556489928517803299104330308685209525003251,51428221628781746635567007945957897497702231861782939545019382,22717259485820206257954094181524471,175075022300028981862534324793810653809625599002530858491632176938274156777874876237915135]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 326248104047822029526733905069546891856188975031748808744445747114625802893902524294655619695650836067145167774767464380916813912277184186532498618031269074388363129197468616994949951589470543390235778648706613679671996468424242344903734863400973032523226674894693593927616359540312500160222136118692538394284145250615671161602512712868982520804405823587921817915141297628174490764582931252471313181512736036696704391412930352851163536904583719093938894233922295508936159786180004835893201309308213326125960681544244286950039248144204073172508900384155693984553417973162991725857787492057674666592684905058590035682473374418592604126300898765172397650259605696895809554757670374956965593572585648945115492036749953167811264465378215608125157788287136728055734010614118240390851511266991004037065895182408105950587744666100457306222393428303523636414606308270079205869822881075800626878549528705793926317673324874447015311947681332047326225676715738157446562019441727366981744477414842503038875298982548745448503103893390502340215590281976046229640633279994350038716473013412379990847300496230483841630910253022651040958995331907419576189452098473611409466152080881249371375273713985854173084675260425149702329829482330299916985062004509097366607818226217821743783254035982965882494714807261513076564843984823519175848428364162336789942519744082334323213408458972300462212778369025551024436137535070907345617999744452921282421070301819506473081440780951618782530413929610435532509250693921549284635660928436943086396058524572068540311358772854894183162683861808601068536171539318509398589037033140502069612573981071545668428933448330780214461596200818340498455234611574214264624804443906581025874054047584445708267077328157645053719262657035290883555467499554639783310473953040407277190685677429762863786051845411698023526348901118631637288958038805619712309172024145148692667356956618292782518382005249839739040531750501668756741080756787820972604093271443367551559229569560956903217571241093227265111102733757716869555311825795531076084054836118678709848061181578883237454174139324920750000645596246652755573765144987225563295215214394040290686564057776179052311457719523724930711820058945394459354690877965742444330220471026286500259205996301836516977922292170747890948577515488499906830993120526697706432156299638989486648725710892085545504840632368893951706846803080794143833803814325851061284659381314923013660074053822409170927552296209147782825648061587932111679546809872665930607581861725651641627721812504225191379362525722407268696307913327803128181670599423727807022329507026979639864747680645867806941820097463427600635750567263069547950755938294037165735627413073301293450007571601000070707644843803754001378768723902982944296242570655294814352335448622982281483651855341362679645665686913775938285601089630934870795429649911803397563937302025125001651416638972818795851474196520759182831053122808527236268533419048543221675505974042104959241084794643457741695295783089666490097424750212907762805426849579112420739541254259381607941092962150382082094549114048974127510779977479745903854859556067511830999536935608689778602769446669799954597386)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421294165672377010252983770448540927475281312997293879677156238594,1897340247535481102544893052731613381724964042947655634869347479828759313744340254,22717259503954093588206726867985695,309522645665328900048004386,369129250512975664728572571037768951002685476793167304603687165017858404951332,3070159005391055660314035692837,1897366487313076699007846525383450241634166930938484197937700290725906563378095398,33832327020622881016240913838122279,167502525477800362327216089487285265705,421294165672377008426017477239335209375383852743025014503063332196,421299790715664671130570718840212382294551718699858755718369682882,231612340956609288200479917565894526694097805182313094110708046141405440943608,9492781785312724356031474748302842,1043073832006327799693175078135387127659370915150210097186146462521387299805761830953239225855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10634674639926194668429507815328885215745089250331032808608040399470230201051050324051944576813151042300651155905358146234109643596755108957062419177666815825334513415509225674427075373352582448750117019605650261881832004385156084319997544384244621691879577777686428303082638467813796888304777595012394639628345707604425964724366249640768590512662499534226482338378944341281475176757379777839934282616968096676633592131839780677446192935905179170253485931285205601544812391182106579230099662846248671328635399322764380599109785728722433040130222242024358774376661549667032800332401920735558912318583246478936912042091351501064471867771527941595376140053474954371215654572576816376535377906982285103033560126248442248523255375060590163363091097883904855346670289521509144388982861442140657029077994436527501058694863728249588013002620346929572837846215669011169553705902213240559938217751186242662831053471671190508879714780631751923192816476514957599557812959499385558622716434782039319646195076263411112490438612327185055237926201614701915325690141670435965561289107283501915847227687160710515530038876293549337284986657428791803449402330921914029567256076642568335047674698302848943441088394037348618110931970548461239422379100929872828167490920712303344699532356700641680243457321669623884452063846203039516817307078903262943295010444343645216351125761268209287544571556842745258315327814756465827065733603346166645144747142359094962966610053736267883594470135512940072669957142825000875544248142056245263787234499497809831050276802524862539459092483066671841248633279340462912042905115961117575964089398991707208601927783874147750291365717237216607369059792916575014003677564251769131811377676339938671136549808222453124386444479402744720413751274959188908667946144577702848997422979574596697714725264877163730900723164078016509871591900036086575113043458759115132837749083599187665858594605701010702908495844301450377035487074053502477981523779656450076660495588989206253421681599176777860727940549408257361526358060911927163017644764838343060587593446127518025897030624590062649089553014600769379141152995725086446463338272129955120607304098409867688819899665657362215663301892909506954228431062981415936834089835808911680685077806387752525261036045363509898885893145651012514312933310540996504006157973860949615441310893729009018996293240541148022290572688167166683176165420420906983239215815310952552894547406018706966851617543096167586192130738608096578879467362344153573814138317577826538297521594179631802992828337908741481800144372780674524737489182083187674032018241444609537245608023857881149820545713937157263693460725676563103483362456943567704056584250801372703941892130535901148447633646438450208677498704870081702374604932186708724918816986342649907684831985820711536482747792940901437390603471186053120)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [25070019017977687357384608017163800,528176726389724575761953505603520090121754,51428270755449695356274206566835969356528772480429520826836512,64472426158248702742460201314458150443,34156647478486546852604745595627052,138255939232536870584416698647663748653,3050435389646198234879079261742,3451289532052378717525784994766661592619500037513216820857740473574959,375994377635131856924747317,421294165672377008426017455461263726702724494161708517852669978170,421294165672377008426017455461263726435322191087050138869897799227,459410260233473144847771298,51427510458053834036379083918367608702766453351581376691021475,3050387023758976494331505845934,3451289533458449506252401485865878423418017314720144440417684204463791,3451289531047282307107677483686424321624532600671717753741242966910641,3050406367162404157555710797497,2535609513438434796097339107006,6277811198713239620151758416285479530307739597251640469238,2535609513881156653866368345858,766329623133746296705082774883314654738638165955749691,309522350517454505678579516,421297581175853815018941848639676957204403418925403084410116286319,290177175950145438522713968,28272734678792665879387839277087836547572378125110898998352741240690091889,28272734678792665879387839277087836542254168067756601799830380375486408562,28272721198819332353125760741303787366228810709368450412642587938678286195,28272572868101017215188462403669939317737760372818437002718823871421523828,28272734678792665879387839277087803875146943657664109315868066925738108789,34535439787401395218294,34535655960183509002103,3451250038937906598162665764409709392168174867251903205193359184275320,3451269787604751599745181777317969157556994576226678098562879354480505,421297581175853815018941848645658483185435540353001822028922005370,3451259911965250525400745660556126898178427237487075814380278807177083,421294165672377008426017504472558387016740256796224065526763005820,3451263202974365167811003004195842941588587537288693982280634101311357,3451263202974365167811003004195836958845661928948165689712027762599806,3451269787604628943231960794389206136653038340835983738581457554024319,3451269787604898719317104902648371558871601005908305497518608980289408,28272990798286003810480855121426699870439607354584990589155975292114610049,3451289531047576561219492842339994347410019716945019853050351136450434,3451241805188112467992443047530790803133626531220541707745777802979203,3451241805188112467992443047509007414738703329895394117641903516067716,3451289534462785783914270408079604731131243941296521311531929726527365,3451241805188112453025934459844554463390912288338501310161548244592518,3451289533257582250720027701423133161875371989404869066194835100051335,15543011307810661192136630776755419274540116495376170257668362486969645247946056411016,15543137330317209006876587319284000340970137271447046241047988814161431094123322845065,369115557016813473929847703174672748319172841805654106585219726066308875200394,354641545862148949501901330048586759837514093722449036080287528065319733995403,359164674347981613385634571650488631238032452498450620613078839940628840621964,45168479335202637537426068297735976879794496284224743235866968762846685069,256304671069313787247896462,28272572868101419096831073888475597309556672398797700323343760500940777359,28272734678792665879402805784783356843083841619849692910765309251401197456,15543011307810661192136630776755419274540116517156900196639608061628559906496554608529,33647816052534278268818,11151712112846314364934975364545932863573763987,15543011307810661192136630776755419274540116517164876538269043963600256826612363732884,28272721198819332304082908451275829661505042763907235177481605605338556309,166172485720110228386743445378624300950,1897354724970185070733411947527497823441011880108750975433446370402657361355253655,28272977346295086751675108325258296399039976656192555092227119122649884568,204719610057316475021718918139340957593,35422018535405177448346,3451269784992594458623674761501809132363244759011473080288106446235547,421300393734362845010452144430185036938607169505947619971195381660,3451276367010823737461167210247955130139468634677477957793032853956509,28272963838339336708883912744439570540911031449990879468439207280750012318,5351970707595074376249828512228855956167466230660159792147920423921567,127328348633584936485983279323180394697032633794860144512835708893606055272238633128699808,100622078200850344358470188937208956134693197795196634319394939459228504646042974802581914773600774049,20284727257128865654763457466509218,167502525477800362327216087286110660515,4449833540987103141,309521760167550375250667430,5174388188365004036201258565752805136230492081,421294165672377008426017390105114500606465652025130175768482981853,28272963838344358463832006223646989382382935910442705053138277066540492767,1897366485546162183351148558825087770702771129783507558855341770100633461599283199]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 631993408984784176003424997260100918695907797023043934625035103207345154568053509719336922320779651345087734652906679556133256151854624652763597675106792851926314667577042375734636710361081065023378581983412452779638153825820349122731994398823450571102269950918793615115159832255303560968698805081007277345371855862290414196160858796581549674956606326524432010519330570847223054525720115698476217824650766767212252652742404634241875708173095286462684909887522576203510555408239841392346328319370099953607189348185080113165905268478017384593228420353509170427129965409549422301567042235682282791646789973840570526586915413714499302369504152856023070760173996280724444054240873527842448214906561600212810807221957031982330676753896233914928030078107270967305905766422746675978840305017125716522836076684443169263921669116334349003442437882706756880363005616068715448956433027477358067311721585432471236414169150323934167918668989783201302831240143701300267751341042187124611519854985241652852293654813749647899450628104156303221111256841666788736093718370837465915323644840048526876711856022434992116609807397876620575089074661648169825849106045516188233631296875608622908893250328146004093787880469539707852190851130315286788382159718562185571028921695990504807121717642707502904708466581526733533563866258908144418857390960957436421496176736331501800893871149395477303436386457820186455741423721217460319820397440429447407529340960709192820773844449478047504972508109988873283256016764429281675099172446925520427164456870703196631233164716049861263602506423727681342883378768695663423483417993015244620773649065167452324043789915492556924728794067360778648833947355672081129998103195864233289371669726144183127545061123168670456478826213027576696380194744701260701704156324128635732843453690954695938778715895796294244371256425100084477383288776913310724685465147656944103706696369151210426747262936379293377393587105415055646290990152798332780540625308597650245112399656118278960227312383845185996246142416333016725332747612305680494525866206058684824789261625487268233917157633129939179070004268429215859959315538171412528607930781441772481116246746247123620205990729960577210494960122027966782977534251936362235250563065377798115311360485814460310696125953569465359605128906968840569982828456188049814560743401460295276512020668519298937226960757547578678217583264626813517035243529132606180250429250071605813658943625461810217741062796232242766410635922922387064134866115815990748256299239308220082730554997418108368594121558332179607986485434333000563868979943524623718220066016869655278176619011968653151019786634240175406946619405935717320817307011760601029523463523706843031156227571519738135101513025039609373389096002805861891289221536508195030929567614277863629472590619906541405580139793210845598705523007667345360590890952440833523244707391493076959253615123425090608947302863519157637129148327682234337695044932369249104785892623749722745548524067237606433382356319355964791342925539704943672016729909979720007528090299789979750461848833429392179339628294289669543953866456390391842922898175372275095703389)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1897340247535481102555741061615651766911635314376973848962689282863187760200689692,15543011307810661192136630776755419274540116495366863795528003145791354706720291170333,15543011307810661192136630776755419274540116517156900034152541803148833255681071949854,7578570627574425953637990538056146857750061032873183666611124535379105833007771090004648042045655262386104353,925118484811331293168700016852556989471442997176902303053115654118544662215856564978952718970897157761061,45058051393653988516827112203939544472555278540729261057657951666358364198,43291204328875604187243814703196625956727794643853642099536345465065744423,43843344036618849290238595172178787992923883361627273023949347402969688104,45058051393653988516827112203939544472555278540734097351304278135800768553,43732916095070200269639639078382355585684665618077383132713073484831303722,42959920504229657125446946421807328735010141413194299838534870771765782571,45058051393653988516827112203939544472555684258259277869588655662384982060,43401632270424253207842770796993058363967418104938384653681835275172358189,127328348633584936485983279323180394697032634330203259170934866877997050404423725151397934,1897340247535481102555741061615651766911635317035754398700260712529753833553930287,1897340247535481102555741061615651766911635317036728093050420110492917417850611760,1897340247535481102555741061615651766911635294436038705216705005722349095421618225,97341202113675826471911435596532524083371229232601493991482774682579171336162635244281292388722419762,1897340247535481102555741061615651766911635314376973660781295168542261509062174772,1897340247535481102555741061615651766911635314374458641990442361409692051244886069,25317301342064067436521793714355596403950775756685983440746603921219316362936545355832,12282968530377239301571067985499140153160790746483964150316765070706604571046478383687467541637177,15543011307810661192136630776755419274540116430035307640380694878501800224975726192699,15543011307810661192136630776755419274540116489935640882345834148949512233218315266109,24771844671097214119579373585179137410114134037678208162019003154474951888774699591742,1897340247535481102555741061615651766911635303740634675711116116048998516042016831,24015492190628864552934718363150400,3109777922941762106782305396801,35892532245116119807113756418835654671700205825627743705728536206060431426,75109576449606548619027552336482543699,28272990846015881085563374801159026312705143056909465959133745273860171864,3451289531047282307109504450001415588943508496564403026431939642828964,435601310799021040066259318857072300435639,231608916935483533026823860060504366078080479223151456618897250051902843693331,3451241809004712925743969576267187019948183820092637748287801643673928,274490611761449387114373332245171972428,2535592586410618531089360660813,299846662153940440689715534,421294165672377008426017455461263726702724494161708517852669978959,109621231840365317970403822337229443215505109428560,37783417921032668588374,20771693325832642687241608315349341,8544860831795837335086489798373325155189484257817743027253531378617943693862943155745070101604712,3451291176551839628313719638655606878975077205951911534588267506608622,127328348633584936485983279323180394697032634508614668600688652319155105075191810420877807,421294165672377008426017455461263726702724494161708517852669979121,13738500533277701345584525480640814755399772660,224887061952652819706456565,315254232103632378400569018203566103917452808592672362022888828652169407906199012465019458446009395519288450418125311]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1651067955508986168648784713986079512256326298265233772092399766582315830210747993609992472637965758294215466436883358635461226589373243598246776819810661122475238449095613503856023025578956069785077606708355471943960604665687993964316817026032363728953387791974573030391930200777694184468371219444479939021408974151936564522822077560324321209487485094046350000722984773213132608667487244331020443124324203706691728092698252560591125390036667578377165747649080959073789297527976984955281703555000015626840201105360198595510694969928793030933322624440200134074189015383306057031823841126494415237085846560939499253882763899270312059687048925788934504141564965420187560848530983659155302035196602389045081492940907948028227272955164287489076763863653218458393916635210259850568502516790270578743408696268799754078124348768674859236188431293186932018107115412733262275303075698647600733807901515545603106790170721471441845886374490635294099459676657130091470150696350813085311723914027862804859759973342074234758896596054573206635543771922988077451304846686976154356155294750035104322700910945824794905170666993003741625409560025473393669246158854051125057641664536101710003874934044562485145217896582433210682313781122608797937261454049391072864700900832520439260247487560068072024041401490158623953528387858123187905517516785844706559990489229702290727555473746821108345614698329881201414909905957285348071374243564729533803539386570326706216919322556675561784091228290714132947892001318140278370748115989669696987925459499237135379853840107427599603350507330565561497151660039867764648789355907032364763078280251918998759120890530236345006042323625706993942536980624038212942033787762858488324895815741952619288489934499879566424177155465773654621140901618875153114466482922577238646647551157393464008468885685550740657265458523457472205429300343676124028175188903821159949711198630353411933602319477318172599386411516108850670023208964352748454589412328633922195443331922022860100132350748191297092423812590638732037895496069627385582739290182662398682114158587025799858822380533736849603248112718703359742318536197243146495030994958115970507992673639378304032432388132127163847976781619275522167830933036017126285596572565886302806356949336254315383378842066074800209725797546883756379768269547209442637029587406370458697177407276795008306011942126184884682577756494690232298901016414231804911796248364967932293112638463841830268154684190984089939227225174258822351596309094856309833257471463971235150773787827935081285864821275822091986231967364987962090222042277191847944962428285058926606430829199742061150964378383521415726571920677123649800715285730017488170742536749364762039596986440427056277280258503440870113833899994334799458118973564521113825588599301017763436525431842029172086458704150308152236297279954606076797383043573974898901389867351220827211664672640555034237814445633070159078963378253408851948890586143867083821851297669284301607620105782834501295818492895680903247942621649737916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [91354825628437008494630541273189566572489729452580,24339891873029890508270741239015975,3070215825937757376390993586729,15543196618580996433191393148758827867840658758343198661912421322840630927104211331687,64474454409112588224182001187087493736,3451292827882920649586691210100530836210071196156195658901941038000748,766331816768990064801486087483970430310338778303998573,766331816768990064801486087467045468835733969858112110,766331816768990064801486087503313243424172845099297391,766331816768990064801486087471881172114192486556936816,6277790242971566610853774028777624488559408736057659665011,34683500108955326229108,34683752310534458976885,309522645737445873887750778,421294165672377008426017455461263726702724494161708517852669979259,37783489987423336540797,309522645737445874961623678,276876482852898336198142592,379611415068972046080715394,1897368296233119756549139417993863062280915950450944963453782921260185565503859331,51428221688648872830143451458605947840068477440678219679181444,2971192714266678324347779590789,34156647478486546852598143961934471,33831673308485212695278006945753737,33507134947786305012396238086384267,1897340247535508072376841970322265187536488764655744219120617323204921285770390156,75110144763119784046696184388976093838,10013482304711272339026357422788370598418921789787067327756760112365811833581122230522822442003087,1677063053378625584836737272306649453734544,156867727846904408840717657774124083858,23071186803397759288272555368431056647904638423536521370356730986915435182912357444249,93547211562161028175344414271512174780365220522658,9168609846400750492813478274312870,39881383658228796870613430416479365799,3050356800170584100454366063273,6277805208747396149979390520357894853533883786498220665734,28272572868101017215188459480309825510166567157365987122626483767754009573,3451292827882797984077560311323679068475226887137780670151659610876903,93547211562161029392378130639611159832523335937000,1802636564730466354233989180393,7870416797987819178001300456385514,19490470773276152904668506772216145971101141391759607310523977214736740366740407852813272591239673278621016263944681822079894015630322687]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2760662821062890013007859464402245508053720754550820566702742264449154652002940305639823797639225990076942219553737497080328585113239605614100050641711920750069693854161989429205630955452706081759020527819017897334755518444952371688224257233940565630519093091051244891549971681532088908431002527642097137799360554051405142240239309024308725719537303531783928004083571010100265255076355214863919546596578891338465361427002112531425460622377082436153737166007827400809783833510965092224985252176344094141233383599536622621583386218142377781763197136376871752482518312752616783149137552354341098315245255037601751000538206916629330268065148224831016256362755739508812202598319644296129497597222666935443209966216082920670339916471893578714408064911272233458284156985563881439931556058976365641059159276442307460800009284938525209068405830987259941319263232098083258814571159640182783333406433660127124638118742545056495225165169698010580742947120744018902186978980304556601794556435270442023941054369938189254479785772516803975658315310364353042290342791026679319047182524145652675680957301231099372922993408232223134365025773858153018726433840101929595698574530619158498066014966820276161179404794596403557279299418943303548357450096618192583373818959511325594518787775355466730554130379544413426580160988911532209273646867192643656563254258384531413131855335890639706745661002114451517365534765525886111565272983999156258638384278486787840557878090737073490271043999818131999702319596675713978274209112123950806022011633243873716096676269477920763284022738429778633181351142242510177304010953310706060833188779929474360966660438699574860954229108290277230303282507732046598290188113033160296993327103845653976860409538241803646928575460100572725754921636648686278694173016839080689717903786523486412383052676746428976364894805059191620435254497616230101589548320197067583599577696332010768427369351389365424004007108703337654727811144886552557619985904337030400821517648560639403596201385228793015192836824894183794199858634276642062377181458138122758259297109030037334053615484514944451982833103171519755464460137017514015881476490808820625897429853346728260271403952759648358540532315602725461240079703012590655119810665474558387932438676229333130032164197997075848862193650347471073275035323509016587210070274343805098253470203294374819980420904180827706828132569453978960952418136703626082632110168980396655845880450623783381281713376238647043947023842728535036104152436385659910659317751460045818798969416777336860638156794913389477498235874353834547871131062142010226315251254250173712413628997472091702891335698416967262246648843303459765272124586828445621477319243042333949751200760539477847679471237882786890740625184821740965933946918923612847798824405561178318629590310541421046691837941377464547757449676435994497405126546176988607005330215517117038064910339056283211974707204903128522031304404366168301152823924000229653440447287951648283019839367779572602861733193188661533544355857990963753)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1897362866601243863624381001057601950994555923004694501153333299895960357458324600,10141789177232341332106342524824698,4326845520656268923980413987242305988397313153,231611678051909651321212965784199550488863249306036994904755827526035512929419,15543011307810661192136630776755419274540116489914370881366559382275145987185775127718,694390869575053376772256135500646000497381417402412053277546000952515581125224951944531048507607444532429,15543241087265839800844553102603003943697227648582260172421668976044033812853284580593,3070159005391055660314035793210,309522350427382513131171132,15543011307810661192136630776755419274540116495376170744485826400450994957406921960767,309522645683327904588475712,1393966072005891289404197322801251133304132,20284737160649179937807856760139078,2535609505025620475032042515783,33059303885329165888843,15416433952269241792575319038176589,3451251684442978873792322583486726388786870338998062472624672158428496,270826244305052593585827153,309520579377813059704204627,206050785818193509776291195886045441365,3451282953649760053238259112301673329451651542700222116027154559839576,28272963866321753176355210991750752889225613690394183119628733619257650525,23041778044314926414897535674625374,301056327482821820817911135,3451258266461306250303728033265148258323214039341067103269344695463264,304682366927719370751421794,528179384845735952634327879262456618200420,127328348633584936485983279323180394697032634508614675912578582759552468846266853654179173,231611678132840507789876929629598476374774291211178364629428109744934449229158,28272963881132700655383593331035575092181958194674238694652645152182414697,28272802100057120621715295327741259217975673658684215638065600895353007467,28272909946427615406041519541169793112212171248654465146489858616227442030,28272963859738128009026127832855334196903870507860717454100631373027913071,15543241080932466028806104441758937158724887442734996299400641918554567294272557460869,15543011307810661192136630776755419274540116538915031717981698121001125494956193918347,309522645683363088961089004,5174301065441922004403806398920305781714234862,231608916935483533026823860061601830525025114759011167685369252513767819587055,127330231038771996472867034614204863443167822462076081030252325734614436892839710068485618,70000534797267178362103374148759412716845413283788348329960950518023601742003463163820617449752767999]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6808270750806458273901571011614092165221890992998418064907003478211736314845287520680619304405790627244789735374246891100459475801653839594691635293343249828269411882689872169042538261193789940564031889917437460221448080064818072702193361304707335913097027678055473171765320064113793177109448588835536447530633026301814111069406612079882985003284011201732174585956131538475641469257127138449852655090496574036587803957022454667928125586937728052711659894526404924010353664752074311265940365262181565353983256520947219849586151790126136183264585216231990016380973968649047576939817600143090322925180445070453858142801803027392682964516486152106183105958016993293313634194124330308287622577428886455385567158707253728455068935222298465701706633565668352095924640854406258932486158275172124109637578864679116755868196767511245417183311888362005830623937249405358124601310203435966867864679079313739747520274295096650614051689154216962253048850828415189489937296235164452238181638938814879522395405883637957621512888327008249205180450809748899779622972500075585267206840342781102601424187661315218813808193670193495412065771897363665971192877516118027680496472564193649031891780589782823261190109943503528474932153887778900920215976665486933572566707041379844617224874375264962928778524681165579158855961675677165674489100813679013976049726277723069095991352073636258652118869242516692831066536894712306366054094047425709944631326959458357772550786102030530332385602122186981346002369442312371917842530318322180101380974272143895612566636435902229058668497177058898454306527415988276631857615772837147765020532711365547322524788898569900694089670574217232995384221734381839247239527372964196013449983694250484941758527726637694989030366032228540247458003647965419542696405900822169130918712063547443767621858319547169136310113063957838410820655155902921896446860633999745140815996546103537486099060450645846730485901273132328626216453532023753223665972728530775127913958699334559953594166853561523618019336485240986812881204224238729749904313224266854770597584569535773590555319238196304028741385117515075033125455019617718371018206903249371041972754439280572985895715707181788824633300652776769324923451311212211444476266577390741396670073420993708887718920069224443751335977324316199715454070748031999692262672605484686176039520212802720162113195128112586661706130685498990985456799703506009326184393071802049989817518416578632432700749164794579593637866969102953097592772563422500225183797566129868785093910788004231334174651951853179116688155841717986756090541132903353683303509098025983393854799473416517444501836916886642727302887563291468065461700118591782355402330309661548968087481431570949569798318568825734943641927975705386209900517581920892433293341618364884748333172316446061285678940756207343753375339078409345959911540735461241054014117988354689222887038836055477729028414932209965475875431812307823494319945223559311656329335454991007237291197045889009976940)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [231610684200435713480027575179355248792726903539894526893986044774345905811005,309522645683385090199989823,3451241805188112453025934995138672449067589417758109496553283376655938,20284846164660239679069400882589251,2525695108216388159634749992539,28272707718852025555637515568982534815926265163522763332741132807887040092,1688005245907538624335508336326903075941982,2765619114906811050639287421062212106358599266,3451289531047895320291992947222532883591666981255212550787765325704819,3451289531047772720648723676113864215829494956520523051657990637530804,3451289531047282307107677483686424323733962629036447344480195231624885,34805427035030336991898036299476662,28272909928325257298565967981072341571416083698544501633229437443041570488,3070233958939589835101693488828,29517817295366472904402,15543011307810661192136630776755419274540116495382817290211992766496005377933695266528,28272572868101017215188459480176004686810956610381515427832793433170161379,28272909933262775478449741708792268670707196627491317119924328313020919525,127330230986873617354676430929438048576769883227533672404553616395748629355984412436508392,231611678173288656719533903729322037355921108151172651381064005821864004726505,224887064042325242608332523,28272909928325257298506103046862601284863362505380110877679019294188285676,231612120100754170707362092946682091359557841970765751643603935896583879438062,231611678281120213253486981838151272362723677923637192650061284332399712186122,3909590726132739857,206050947998215580402398544617941217069,127329866699410998768619246829601646873693111744481270651464718119454559726303454119767958,1897362868479044648154610244784427704506156660555756344987332621078238920902094760,1043073832006327799693175024215493793358091340065642459381534592106538639726208652268593000367,1897362868479044648154408936155213418981026585138990758630111151029533185766502335,127329866721650318343567222574465245685167498088794380625235966063244365672523725592768449,28272572909239635631621835021710611182035215734451293777957847277448900550,127330170115407426944903059689993787664653061609380292809562363869902245803462392386858958,51427510544857166380801078673943967944510773461318226389413841,1897355630479507990649756341484510878902240818978147841166455304529187226461843413,573444107519336266894279170367684339934103853957626365219626413135646882137615956601945902302016108933102,315252277749203410865251945966294000970874804702064306285162533785621792324162476767322953633838094265802173308645375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 66082675883852118290274898870222852646281443173203003182884358971874888739648540249241805143317971744745761055759234244364115968781326422826992510389624448255137453512980045241957552148576311700238986703215114288323204498125935950007780130851090768616922053449470277340423234933692310127725081191044298057096247903575272654109222287447240399294263339301313200004189471980122734590099044303478363735402274090349070993693084063953480980768191138723244850147262060102895379190349740278433679686964244085020741595886782837292860233046447826350881760602000553295253576249171038990878265403732076831490034570265831783369271372085775535470644258952146254352049683421184756880458815965959631973893038516563694452780151123829411639697671105251220762448781705369963552120016926758802271823487447127744156068069482131835991701386560357133236539569193990689004537151814899097112209230313683250881551156285649638597476959415749238581943237285266260021759910622114383426303055769524060367273345545162795080947255781760226550254738906042674978902959204341682562904066935682521520277825038223835885771071037146754336011431729911236266701151733598222608109526806191335800550918361108378892759678113388838716057878432717102310275478076368262680430680317213889720936144536869602931397840937265944917783110754584510244583077630982187221179797410667390474074972230831228174598333041020074513535719856959340854594053187986840901984275935995593201427245997786662893748801581301585754170040578209928863853195474086425455878688613123721287902522453408119908521093828719226473330638824110979975146571876738774909430547798634053070281595908226120142439387097061331795734906405185636026629256928020523807377995893117850985670633423350648937260926771251030987579963463006191573052405742160615437150854673452260437064979093236910118026737010854351131196425690877473105019338844288494697023448745422833277524064800659732842825658229761910078612443372365960414452221788207700129498637372499496826171624419559570058537371118368460833050372187178265147951541996648159227886329027925978699404822410499052026181968358965434046803159848078995433984080666703600313221622052137712541521855207919484056861170408538055951997266496177034364175511876596046891886219953051227927997335937320924528145699953940965803819525034592892768649084403622562576126545719973475705172715364008950827557134946848333996935684990323409136135917516689324481381161619699923964146350029937223834925332144508034013186517829028119238690531632225327830485168761628040890706234143459685067086155762069920669069717366145588063178732915460178977575540044584002407799558009813757952278207782067067858828527510323785346881520634312136693929898647538547704925731931702653851445798835890274141575220475300877163444844279875684207446658050028723357226246645188907550097901543635396898316344021069578470891374389974601564095051533650937870398367902570716402372689136117969387891457180647515306280720266358688680)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [231611678254175078739215107937491702493710229574104015592148257584628229910627,304682365702623729241567333,75110144357071822907694912856809844847,672004359475133155836270448244026487658307959838383866136538885092064777842682093141118656730396772577398,93546096737294462871489829302705270766907859841143,566269739940119659594507429348574212632700,9168649468946111891971136759836856,127328348633584936485983279323180394697032634330045348212965401770322777757452627599470787,1372170045477937698844394238300967520219333,73112083572673243645525642276173033677,5263574805029619586935805599109574319678206165,270830671595758262499815866,127330231009105697825673491159070470406079217833201876215570800311977053095922967182750157,231612340835289534023575072520168477218915249969898678961251848140730825355732,3070215825052295635456892809685,231608917191611255092794153113852370750602894952978027740221514994252291944956,636157506278430467297762636205866449266218633469656098699838506109454678778489053129974256596297411867135]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 45062891042759100845552109742586004336295858235464051821480871201854946620883234179381577115339638647717194652507464532083477589629331469784305408400133461225907023056135641247241206799242308928300747788878277638553850176909275683379023513771125160867586897498633931528001022538759002630594087935823093112044380776471971172024466314725230628411968552337797963621455047947478922360127181563487756738020041179770184500445186377320321404640496768953692547929238333031755679138182517011742088142693100859733389777031681257597338699558310740176020277113550398186645708974923673515593749172989224389226011237539804334725483368963764894557768962599507785671069175853019467806917862884499516904285181565198745394096159957430768687520493460596867074220722934055862992485069784724311750519935502354150232622976901105464573418738157065572156849411251856472539290721675363130198151568526352538009074390917013512869768967779184893939177441424825978458635719825190111617494415088426296569929302190236347420995308766841709903841606588456211799186691623201931042279450718951055227347386086082000758937155523066904100620674720895548542225986513873023360713942317182003858590639688322291288223027006153519316400825451801229019863560173217086922969186576869173828954960747602586173998148843486870398433755517285665361852982331794803907209441820537618650818661832899527747479553108611790414543909877856242048711300474215714809830495453220760031246370933179375517580016754797828352324410936940647711059733346861284251789941728240431142665614498636422914360618654104081439242569886709679343026753397296192014655450924737671133385148424706883778133301961435293862856953888728815921572253813258978489860796217740866904064571361702905016435631322183973064195989849126321457862245081597949270680273204021307109864599015489280461554373509357800952590622697982291008101951524500795037698419554730343498960468497798801268028884120474251818623637736226620303196096024811287778959644972254623922578522000334079556904702638340783237048495079943977044518676058136323959519586427492521950604368451001032667508958382106006040168817694546988870637234997164881118425783397975158359168578008609944362640277256653593484924854123585085793222503080947481705812005485679985405909984632884258242221491147290912872164636401195563142824858115732319535724027265068219709895379219069678059064605257326841861025333839055376455328214043906069397873033659482741943285426265252167521115854330731229216290991954799749285953224893740373564761977673638564151884409368042539039342206173821502704486392448951706306502565642002719328629914636847045172213676417504757090882832891488735348383644219107760961183690222048190840074265730946499755893514017842155448325180167172099234645249266569269348465934843252999180867363117139660973603683744845568404133822090326221074954104399820029797954625444236458644134400316516512331338447605016)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [24015492190628864679039905976955445,2535609513881102568889398047357,7870416797987228882221728076182142,231611678362013219902671792790252628904933251614592355581725363391706793161343,372367600176287973696123530,11419337348896609884677131275040715492691980939,421300394028676829067484079886761360609671851087060122882666312335,15416493386689754228425211498803856,231610573947784835840073384971350781520962274905259937130915763663700688286353,10347230279073914539400579564282983548900208136475265998335896178788175368494784526093507027415698,276876482798848541182440083,631625222361430574600788342190643834663572,696981371668339543485387276937086462898838,9655496677275328908412272786715290,231611788479851200372115216334167572590267635697208205405355391287375810179739,23861218627866403617585875816355612922625505831872517761432216089771023746519580717726,459410703171459715525685921,377257188291312268920567538058096116850998912001648301301378221756767196328629,24990186706874328769009290004017846,83085512767594247349213178063123264189,224883521871146326923391679,78433376566199279135784717488564515521,8296868231761520935621828443848187756139557575,1897340247535481102555741061615651766911635314376973967832742480523803095386600136,3451241805188112453025934995122336234890002395859719417607525422084809,11240795275693502025762801565176164871501034189,304674986644530335118045915,1043087758938944821959361554225807650056297895672708087553063702330454703250975760915616412405,275658404511497911595381500,1524613894542657845616575225729198439969538,1897365580478591490943772825942175013052380840824055491347974490804979268439683887,36454045187287943951153,3070196483124643542324197962546,35452152715702686034005425661086360427742137615929014824027937694768059809322670935178527717823461642052114987077967509271356,28272950358366003084506196612851660886425353274732995956871832904273933146,39881627076877574323529694068979250012,3451241805188112453025934549107414984232425100278890776550445809578872,30911461941902279584766583756174201,28272572868101017215188459480131403195084586189149040604860097109735420900,51428270743471957304822678424732925818974488019944694430479337,70000534679090741153035120335348125126523052595909249684166064974492694305558063359783567758308848639]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2862152534407109689199247491306897130963812493781166249158869760671212307866081000433021994402438237346385469059863502292042520233578674410707620814083756354697295949498287488285752982096944478141022197963063844827471888507834112290392273750827754487156784784998392736924445905791688104694840736855446072987393695279520205965280404169217098831853741922902524001567443852242419104773883823441119140042097488940591608384663106129201341608966340087551332386328706555739605876413052570090822106052631744800136847059954250913628252988312782774495071031082855706571636001249629541710555057167863971279460632937730770325059118465629460189929169111692154049333120565776955542542355352887348607435915427894343194348142360205816031041923660377379747673302169158378181991934344936265266380146244284937911138890661297436515580162819591445556441992534017415150130906990042676153362153460566924607102523318288683864237061351346076413494450279819032474375071348819625783918894873826381314503020142099788770772716409329404483106450910763835514046364811436855768256857098375715195756666990932337814659106713845655809624291137276992729556481225459020104591683376877850317248265112808033595380639113142140271690328331457291805999753190928425933919409534485175275302423825634883627775849096002635815651828384381513281178851306334569603527206667605468150496263593810947558626056364847533118768876348053814130061357418343202038281039993359113673946354402563217446833841346523946336884771809907532183487324818636613954745767936938509957998732566615691247067401329419880497345904135102764733626836483208245819258847550184301133657991870570673376235721269880521965351938183771996366178174788470617466383737069334230376163687141037495415463190534348164752305778147718247112253681413736736556529355497568535814412633331603335356732263737194475085023097335260891762469402420014168573699718593524899471206516907926961616756395017006663725114970298819547774463535225634380012103473861760664617198848097742202446528024064531840173300175870980936210645076479128276546776894307942247739305029442694962463273957848681037664808600301260320218057658808261940404322148069884437430288695709002587861186598142501493233620985844478179793088812137394412223115767447849737936796291860289096657072564886417066498637881372955496889101007630471695009519959601669681703388657143963931381934917701330494594935931421632593443658399376121897248086780306661679927894892296647695079004096812250078114595608260535598017221732811668770700599922162187564362642010117994852159977407857500950330053378814919941239797089600313018227369730986460256045019073101012723898333923510249936298490396068791114724511002438069094204905485087731397410446508662303254325891446951523669635496026223446136248552437730977753883562235873932315216915268738492445551484160037656209995854353838960593793188148469411066209644331726350495966934941510527189023982142301115551371453610841937666401413147948861939473004343587233246913761543009644448)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451241805188112453025934995133227929087473900042607495701662027133962,231608916935483533026823884010864142890911056612084996711422671390025620304907,20203696699860567391509100359103503,37192905966481296634897,3451289536271081587052304259960322563743424900856176311048091338716178,766335105593792425093944423350082745256039202889315347,304682366459228466641187897,797419127715232370457898480406794437290985338199800641691132767251927260427071904824613885674860297991235,10142324016894975928586517913318611,22717259485820206257980483534894292,421300393317431268251924047073338797924985940617726403092488828219,3451241805188112467992443047530780833761398867522281565801247690110269,231611678321568363388273869480125641366856133552621690740317603930461331961152,3451287885542724985901635328717243095935971984874881341490548452537665,231612341010570329393827009817247543309471656112468907931474783699420306126153,3451282950034149432701616374889931363217747508872828944917269851321681,696981372074007542599344777727769940997465,3451291181574281149379302838590749380822911532600253135519561297081733,28272977359456511175715248853735418927701291225535201222308435134375704020,1043088755346376356527779289960632593035524439072574016373779408085598396685076779806896338431]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 989094633253768477380898186548797420056903426570978863558054973788418740114031812597803242324679160238506955610252269605105941045993455396448077006630268321565432951987291521283246040339711077085473214903923421795651839925196906124844173944795521535756703235619087322052658570567941110228134267416761857037067088353060138515866168934544983257534258022061357512380963712486299368023611660282292711951791508811812125999816754979836231009971371725012589079850624969336461446814586867674994921228895612641008936978019548314168756852920822026208841966750179270472709668914153125061883415253790754157437970611921971746098140694791299492414859118354791125192094916770810313953172646736906413152673842390704999410267565438558635096959720319638355504972664586352276193962405802463520689015077022528688578120645354328321505417839787778141799823470602238264280726667762350884201706037567043305730808277309706241121945743425202019751963200399825374110685901957812030434805257938193250720382836902494184455252580812245881212978374547866784597653391415760633721812564411202881023950061209705556590604196766491343034355665572197565028126055557840612105497027067882914596020932364320060083883935669153137588721619910153595401814325093502387362604995184493189428516772297020794939906254689320806264154540026372825333598148188313809076742743659473152137346788272611559447866635392105339468771183054892542082880759700851605870174507588924602180643292914220321145423321468836106654754251407965639987586572297572463785868544648826079181522407957092256965284382042503978944507014207917776929083671726006598757100027989228751511679819972766444819204617394995878771675880763983955144463528048854316882150692172011220605068321441420040998220924950087207076533862178146999209208694901107779757805051171581360818635489263553383274572463196449448925462421406573060941609113768492162481468923106794297357575023700366133956095466349752077561181404322076380404112404753431362969050657267409343235079592543335952337738872593244294964182925534786838415661586479859074386180633275691777034767641665023923195235639185915824922028812883742690621551310779247124673733552828094241482137500078402434402231176732333918057585564540277773896694829324553661074354915532530350156629687072403015769020258212127924596966651183606773267535962463592033243359730548209989237774287750116477319714671215048911995029756983670939870993881234196265780932248378715162272911791446668948450719997401596574152384055723524239149919051953366416421887744263609847146552278649845808541531508859405428254508370008200536856846856104198673877446237766352611209171836352658195362763084732950539881865550223469786333114838576783376046848561661026739423421354589122957891774814894739556651266700049907467207602315744557719955153512680340482859138461622805454968671750235267502446333373253243658186496083741834201951569285528029389521982)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [231611678348528310055988545459159134453504150458526222583587451378432381728273,3451241810209916458938212282923658591557033170709386447504619223299613,421294165672377008426017455459268911054350941929342035802257798688,231611788479892338588699055934632828105754134089364611608857637502996796323361,231608916935483533830341957969557294467736947659335012011958753070756483806760,3083080195863642121254422179633959339357620863487245045793930070662978153822991925,1897365580478335363221706855649121665136954877282219316812430907862721911786878518,231612009335734297268274762652480672160791749230668807411944368151340153484901,127330048883897049565374793294083802284295571659647233766425591971934566385763752218638002,231612009335734297268274762652480672013785778143766212529725685443805649352382,51427510458053834036379083918367608702766453351581376960182017,3451241809004712925743969576267187020191592542377086359459567045097218,28272909926679752152691642073938404715915429638306801048045320107163825923,6277859093948771837147877037208318254617301962427040970500,1897340247535481102555741061615651766911635313712846787395731707635438503152203526,85080733846228018282989938826931910407,1897340247535481109138161319704576673082541167904797335439185974139899393686288137,631628548027538751969721620328068728534794,421299589848409138757009294441289773186586094224501537590442112779,421299992245051066801514679261115398749718895806796271210183177997,421299188677949222690960021345135018430797846953700075994014988046,421294165672385990084641959195135034003174420819254405361860261648,421294165672385990084418940850790916312265943126280966279516829457,3451241811214890335564295439142892098120565203046497159882665370760979,28272923434626663913564941055139198889109979185353537953454713844202911511,28272923434629476104182251595829840790238681088717845684493485641539958553,1393962078722730698813126250229359421863706,3451241805188112453025934995122318954439170353824943457205949794531101,3451241805188112453025934995122318954439170344153241536171368216508190,3451241805188112453025934995122318954439170353825533789058299658680095,421294165672377008426017455459267450493062786741814552567124703008,421294165672377008426017455459267450493062792349624750975902201633,421294165672377008426017455459267450493062785856154646654766069539,421294165672377008426017455459267450493062785856154646654766331684,421294165672377008426017455459267450493062785856154637858136241958,3451241805188112453025934995122318954439170341733618793333853052712743,1897340247535481102555741061615651766911635314375837865665039446507729329189959464,925118484811331293168700016852556989471442997176902303053115788010144755005831431885333012945026277095210,34677824888080980580525239387074898192069216364115009111296085798138328876,2297546659385288800736675166432428596174954579572982941842074858494210837387851565,15543011307810661192136630776755425263043610774656905265174356016803291300688340891438,2297546659385288800736675166432428596174954576245775340820640235306058566408648495,2075225848049641705523418875215747813096676205689854828463661447734936079350511408,231608916935483533026823860060504366078080482306374830447631414606531123918646,280462238694493261808676167777396068869013009795567450327662786114486943921975,280462238694493261808676167777396068869013009795567450327662786114486943823672,15543011307810661192136630776755419274540116538912372937441855606519470872347890464569,1897340247535481102555741061615651766911635286460995278788356165709660709723223866,15543011307810661192136630776755419274540339562733801092913961438819739086410234771259,388112696657310662241527317902660608201349948664692364297210108857838526379836,2104868622894394651551853047377971917507113321761987153259501630004596402425476925,142249988809802177046170133899151424149901509488984501606520938093091028588242816400570174,1230497059633474455310464938950570798100104176198518589014270318571150755572148368145973491522,28272572868101017337794093445506064516511137145961080294372740762803550020,9479583347333249117605996478169004887031714066856712724085618996407322488396214966234001460213578,18335835010627853587904977486782171047991957815383349724644901819047245712126579881803,231612120114239082563600780654867532379435801110596800726178189574419331856212,15543011307810661192136630776755419274540116528055242399893460623021577759603722991450,28272963879485187033083432227679607886310572478081425990756055490583508830,128625346823250383637154013689672577047010238019426,28272572868101419096840053354535423717947597063542034172158842430439733100,15543218835280621493811386990118297706925103848030662585122656595666156169964188252015,11882470961142068661122001415592349131270902005932799559507174643544890327284348361865466103347056,231608916935483533026823860060504366078080479304320712742719258496281632094071,28272963838343554994815865231780468448027867692715672129977924721191073661,1372183345871245699300009412817991412660112,631635856185367139739608831080036301158289,28272950358366003084506196612851644550877899076009375904778360851581024148,3451289531047282307109504450001410936645523249358847863107228661626780,1897365580478685850757107853181459271232902727595986202879805613856012383896385440,231611567623968102672290452533416649971687106308908838328343153773823912621986,231612119763675845917393447313885632133741247462456550078609863994162107299785,17000250147224763049947012657926197020063088132667563870544740138432220654494068684752,526319890686373931551070074829069280871730175733506635295049247942871689488698870366368947650920875215897212488426770707795942290505480007243141737928472575]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1071620019926706054421125042296956208546391677070414705958536978940347301748075194564492061903449877419121031711675907582317415975707827018648908414115748926275261895739663248390240119237684370080789067417233225999953807746039286848096156157835551718832663728654789990140280573305898056374641640955647647006672727584402263909935928958922509376293675922630864665580958083362344534458664968493397636986685698850784143408937292050954052420331663404782629135317086435204729228234030875756875292638135056885751797745573195319861995708189175030064224135207120375623603178513238710943345316965679940230231159089803901911317720320183827239788968819756022907370708757666537016775039109491731764656069418612918358314430926766410345585966306608134930747387912451325379968967647685522659505016424188083462118228090093144360216501421784143311467281584473940559801482046562227198269461293340513148145369101958553867675479061811295586556701364556799511699934324675693656675591229368274032171515856964958579296394868697660786048498080795295147662633223763851753228566675071574181755826026523653871701642825641713180671673740536754639212114300994250214074427528573575000220000415499517422442712934034661164579166609448813392521036421867963451344046530155588799598623923944493004777105565196048903916049839473830574682042983893101635100324232060391560838734240873416341797532488494882063613997162151983522598252379894501167329916668766915697524025437406550231686059055835847358597521904070254360844962243012864024166573236754342156001389118103428527697358057900019703191065436338256399461615085730946843215484308208837002052024071357428013737488068507466924788368076952631954409622480217433803784974658984438543098092923019430795962130629876512804471361235872405389615173892039702094729606314522947701544537972244699653241201815232268068739658225933786654805676181971625282148801417470499208865288838942213752937294011246316464289277906284978648638597245555422059232787555058928159309224161107054925893376575816351334767632856975341142756680432888474188978017124362273520189207789132023020382397995614384585823121464960407134094901590475358569120027089354258849362947830605706823234857070073995765523952452305794127096299822272277538815996177644781930794623304282773983131568442798862589943263780218142564167955650621537357995222886296602819451599730331514742605408752918182466089594440715855036212512402468628520879864891038212923854835067087943336230393760111341422798303950439998383869163567134423923452906985385032384356224526370831168838070889983039456752808724222148298167777450152437203460773982147071265598652129146909837285632801729900317075314128576007124634024974248076140973323894538754298603341631906354964546156541241620706396659507504481081660395645107036130410830143232211959346778977244050841526782326915754436323964571504778588203990718530239318042451563896560015609333483311464731503214813044019968970334567741296684246300400073320057017311605028697479660904293023815983841721460464926846971081459594526038181293685879032381461070021600279559797433236994788470151610495035025190233939470655096188831133707564428619451860395611330298083803861982095898955550588519109048037261415620482561166119779889326072635265180905797933095147407055431437043397347403518055020819914749)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51427510458053834036379083918367608707603190728598323194673391,51427510458053834036379083918367608702766453351590176005994865,279557612997326729031929519457015694588909338040773178963211204088988980656533,3451281303524495701077466708840511534872007686984567337692341937813949,3451241805188112453025934995122336899503960665765506320797431531223537,46449475703856469527965169212283906791580572269809263410619552833788359072684220614381723999786945780459728681469,15543204013894413824698700126748662131753636971529117314639780995471909176162753886719]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 571672177722384509141935919456192072805577051263580642535724168007386802280952303333742614137458781846659084828269214741582745203294207509724716688782469903438536286120631142306261966538872370600829125969944585786453310628457705603297109993180670855816246922906615312853095762843197755066615327259310349141119302642892297041490119975898961380551234507076710426360002054897274937374592310732278607193392396321512698283736253652454896415770017336275415631607916774618175926631760952445950545064210011638367648018526694381901186132318151664899249172780783200213649251443745613721456123287764909334339902815428259306504184532359381548793148786717528401162616202898533990305752022829890064714242822485125921256642888012046517062784429698157515045216540354647892483629261630867605067330076869118943229848814214128873392838666304067271969693229860311489594602608342052737874927692324694282785854953181076233540672139909630870544528136906462105880335715402025907809870264958152496959269823812514147558384278537616987434772770123916687003223278973472548055849712640887871841569060033556307177419134774239175121416710408093105849337511540245686826509562184651905658815502470862631317574432177156434708815497712942838632567544508305034543440293905025163487119258776722666178015658562403577103067811888849372001654409098842681302345639248999268641307331806693491490960076425470084863961104548978344099203426497640971369344902410609097486211805247221289900068006042072468635550746877379818036166834125212744824145341429822501343279570090837639557138598958666365949039236669176586323375969173765345556545486578523076767624812036249716294213667120968772947029999338368098729006142376968346917350298100218526010330323743019413121921207328335786265482908911976985615412384883226608931432823562857398326024435054895083370514377248740782338220966999014489635873778141355115405820011204658583788069064212272570703549694311321401566764634242643524670313439927748381297658124237758153643458650835978985092010854900358131099306989512904723761643985946769703608716928756873535376952866760833686348902326883395441770475021853116036130244680491882225136056346932617511474032737699526293390296707517252752139387478938005815408178448910239814787354693377252056254519922889506491329578514337743998964363491547596163647579344789960479726686061968609082540540823613662198666746820069434352670504350610606474377670171642967316145351966249833975856865630840490884149109464713106723163451411607280270191594345247065787004339726699834152598259189917444305247841081324896070889481803064430220070939603463269831512226069856626125178543248068783412030409065693036384976896161792465058450634995147599141359610411650485045451340203878445996672145092542041662117561753414018424734688929773086326937807732647830547920912240271041243962424)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277772272711649662643931142378858484224420575144211036817]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 146 s21 14848 (Replay.Compact.unpack 146 14848 977270211726844114438398979574672699480687901884247486029015965283402801222114309695209921924575776152668975273581694436988378612334481031871000765220429585237060980340160992154623862099599668703651555729063925539848485318121431336798206680015462936944055310843146914228520223988369175118243150791942926707462968953352115616354876883964202135295122820749959192260040900379117434189710845947294912421521863371445281363360227998825090302336342603162843965671867803983573731121691606192417909480228725795592478057990193341336810334577870116563640326809765135384375131129575285642280983122260542030985954233587635601524217739655222550466284379069182949129276402734353760816161054260925881267080294241258619222669385762447797394132112990862087550345700669365684026046608666802961684147048906760753709372661)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142103675809984530044469123461456630056069934592538791651573760 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14993
  rw [show get s22 14993 = 115792089264276142103675809984530044469123461456630056069934592538791651573760 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have bit13 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089264276142103675809984530044469123461456630056069934592538791651573760 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=113 ∨ i=120 ∨ i=126 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142103675809984530044469123461456630056069934592538791651573760 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142103675809984530044469123461456630056069934592538791651573760 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142103675809984530044469123461456630056069934592538791651573760 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=113 ∨ i.val=120 ∨ i.val=126 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
