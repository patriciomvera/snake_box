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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 37933755179011) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 110511187435657))) (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 7527046286980775231620) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44531361882121) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (leaf 14844816416771))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631276212227)) (.fork (leaf 85222151577731) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 117108257235091))) (.fork (.fork (leaf 117108257235077) (leaf 6641530511650192507012)) (.fork (leaf 1237015) (leaf 30238247673875)))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832446984211))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118208171548823))))) (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715631349911) (leaf 101715631349909)))) (.fork (.fork (.fork (leaf 119309428072601) (leaf 7969714099905612644488)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636831121431) (leaf 34636696870935))) (.fork (.fork (leaf 52228882915351) (leaf 52231030431771)) (.fork (leaf 52231030431767) (leaf 86441664369572614550798358)))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 122606352326811)) (.fork (leaf 122606352326799) (leaf 122606218076303))) (.fork (.fork (leaf 122606218043535) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 8264866511433774596240) (leaf 21442960056323))))) (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 87650737709102135901454371)) (.fork (leaf 94019318472835) (leaf 98417364983939))) (.fork (.fork (leaf 94019452690563) (leaf 98417767637123)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 125905692565667) (leaf 125905692565637))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 30239321546787) (leaf 30239724216359))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540203047))))) (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 57727112241189) (leaf 57727649128487))) (.fork (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 6862972516324592599178)))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 59926672416811)) (.fork (leaf 59926672416781) (leaf 59926403915789))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 130304007577771) (leaf 130303739125925)))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122137102)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 26941189333009)) (.fork (leaf 26941055115281) (leaf 106114751783085))) (.fork (.fork (leaf 132503030849709) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 132503030849681))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 132504104607889))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 63225878437923))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 34638307581975))) (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 1515577) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 31339772715033) (leaf 66524279136297))))) (.fork (.fork (.fork (.fork (leaf 66524279136281) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 66524279021593) (leaf 136902151184537)) (.fork (leaf 9150418326558640242840) (leaf 1531963)))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 105015911211163)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 33539064504365) (leaf 33539064504349)))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 34638576082975))) (.fork (.fork (leaf 34638307647519) (leaf 96114251527134608856825886)) (.fork (leaf 106115691405487) (leaf 106115691405471)))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 1581121)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 5302198343)) (.fork (leaf 4899528711) (leaf 5839118407))) (.fork (.fork (leaf 6912860231) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 59928820162635)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 121509793849541) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 43435743043599))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 63228026183699) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076821)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 65426780905495) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 135804653068487))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903761928345))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 51132995575837) (leaf 68725718556701)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 105785658223678075989245982)) (.fork (leaf 140202699612375) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 53332690051161))))) (.fork (.fork (.fork (.fork (leaf 70925010329689) (leaf 53332555800657)) (.fork (leaf 70925010313305) (leaf 70925010313297))) (.fork (.fork (leaf 70925010280529) (leaf 70925010280481)) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 59930430971973)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076773038304034852) (leaf 125909316706469))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 57731273482311)) (.fork (leaf 57731273252903) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 57731273498665) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 9150666052579048063144)))) (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 59930564976683) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))))) (.fork (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192074449)) (.fork (leaf 132507192074417) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 2039929))) (.fork (.fork (leaf 70926621024345) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905641238713)) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 70926889607277)))) (.fork (.fork (.fork (leaf 70926889607229) (leaf 70926889492573)) (.fork (leaf 70926889361469) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70926889590881) (leaf 116061638510497148122693696))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3490053) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3227913)) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3457297)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3375389) (leaf 3391773)))) (.fork (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3408159))) (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3391779))))) (.fork (.fork (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3326251) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3408175)))) (.fork (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3506491) (leaf 3211583)) (.fork (leaf 3326271) (leaf 3350935))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))))) (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3211601))) (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359063) (leaf 3178841)) (.fork (leaf 3359067) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3309923) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3359079) (leaf 3391851))))) (.fork (.fork (.fork (.fork (leaf 3309933) (leaf 3285391)) (.fork (leaf 3482023) (leaf 3359091))) (.fork (.fork (leaf 3539315) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3539325))) (.fork (.fork (leaf 3383707) (leaf 3178881)) (.fork (leaf 3342721) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 12482723847)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 1105999)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (leaf 1138767))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))))) (.fork (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996))) (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916)))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (leaf 102266258800686))))) (.fork (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (.fork (leaf 138550679928886) (leaf 139650191573046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16912449615) (leaf 16913129596)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 10, 30] (by decide)),(m.upC 14 0 [12, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 0 [30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.upC 28 0 [30, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 53] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [44, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [34, 58, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 43, 63] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 63] (by decide)),(m.upC 47 0 [45, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [43, 39, 63] (by decide)),(m.upC 47 0 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 63, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [60, 63, 29] (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 0 [63, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 30 1 (by decide))⟩,⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 50 0 (by decide)),(m.bitC 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 53 4 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 63 0 (by decide))⟩,⟨(m.bitC 63 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,9395867652,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,151735020720144,81369497767953,362875617185810,362876690927635,362878838411284,433251877556245,50583172648984,59379265671193,59379802542106,182525104853019,340888606314524,393666775060509,464035519238174,94567933251616,376077273894945,393669459939362,376077810765859,393671070552100,499224186818597,21208797222,19596021799,23356477480,27651444777,23354118186,27649085483,55572729901,57720213550,53959954480,57720410161,62015377458,62015639603,57718050868,62013018165,195732667797559,230917039886392,160547220000825,230921334984762,195732665831483,230917037920316,459649822396477,477242008440894,512426380529727,477244156055616,512428528144449,459649820430402,512430675628099,477242006474820,512426378563653,398961164933269543421546567,58794086472,63089053769,55033827402,63089512523,63086891084,34536232497912903700558,178141555494991,239715280654416,239714206650449,169343313154130,239718501879891,239714204815444,459650896138325,486040249208918,521224621297751,486039175204952,521227842523225,486039173369946,521223545458779,21745864797,25503961183,21206896737,59867893859,64162861157,408630210234900743977504870,32174977212080062009447,208931102888040,195736424386665,208930563919978,261707122053227,490440443531372,477245765029997,490439906529390,543218612277359,490439904563312,204533591281777,490441517404274,486042933760115,486042931925108,490440980271221,490440978436214,427975384820241810414702711,34536448719079703908472,230925093933177,230925091967098,525629111111803,512434432610428,525628574109821,543222907768958,525628572143743,239722258862208,525630184984705,521231599505538,552019000922243,525629646016644,516831405510789,31947657350,33021399175,31410196616,31409672329,31408623754,33021464715,31947067532,31946543245,31945494670,33020809359,33020285072,33019236497,26577834130,22281818260,3664450022650534889795930886293,66311590038,67385331863,65774129304,65773605017,65772556442,67385397403,66311000220,66310475933,66309427358,67384742047,67384217760,67383169185,60941766818,60940718243,56645750948,302267762492004626020765861,274910391472294,266113224183975,266113223659688,266113222611113,274909317206186,274909316681899,274909315633324,257312834621613,257308539654318,556419732115631,547622564827312,547622564303025,556418657849522,556418657325235,538822176313524,266113761120437,266113760596150,266113759547575,261711418069176,261707123101881,560817778692282,560817241297085,560817240772798,274910928015551,274910927491264,274910926442689,270508584964290,270504289996995,560818852565188,556420268658885,556420268134598,556420267086023,560818315169992,560818314645705,560818313597130,552017925607627,552013630640332,379611858025047785011482830,3723878398533908715133967536336,290175845748689986590642385,33946116849130403926228,374793864665728548109258968,295012731564574974149791962,2525699939344351588941450088668,27451673835331179581663,309522645737434884140306656,3367337155829698736959615799521,1851340786573205404646491160354512563736802,311907879299243541086212324,23909610725211147210981,2416152807,4026765545,6174249194,10469216491,36780085485,38390698223,40538181873,44833149171,3490025717,4026896631,7248122105,11543089403,37853958397,38390829311,41612054785,45907022083,120960507810052,129756600832261,116561923903750,116561923379463,129757137703176,120959970414857,129756063437066,411265404080395,411265403556108,391704363136410020340699405,391706724319651455163306254,33650536567599693697295,394124871286943072905269520,33945864629959086248209,191337842970898,200133935993107,186939257491732,200133397025045,472847183614230,481643276636439,468448598135064,481642737668377,226526510551322,235322603573531,222127925072156,508035851194653,516831944216862,503637265715487,2525699939344351588937154498848,2357267556681259372349974155553,101210296611,110874169636,37635807919851809476904,379619974628471217820340522,93181881081063554290827707446968378520659747344685,305892768649057683332469039,2079965361398734984301899256113,111947714866,110337102131,111947911476,3733767402735228284338795843893,114094936374,473913975381508598435877175,2535609512110035015813855416632,494455678061052546466844986,2535607095586705494856107430203,24339961177119318538449310005236029,23041778044314926180703757176017214,23041778044314926414897535674814783,2060145022143449308805405741376,113021456705,82956423490,116241895747,3050424500902124420003460845894,2337464144601039569515252420935,301056917940763964056211785,24989077512599129068293972283920714,696978715322273208257674721511243397075277,85080409585215455019622469322819801425,291385511383846930658562387,20771653705709708026163038458679638,85080409585223917500413821525277938007,278084965896596592349352281,302267613945190947773813082,3268312835528038054057002471772,291386101679666085457367390,126291426936989628764777006963582243169,84567363939,116242747749,102286266726,113023684967,102284235112,110874038633,101210362218,1709784646780773366659653855012440492937582,113021522287,83493359984,478750269027835068952154481,484784271504135513069195635,3723878398533872666537954611572,3070237586602510439716137668981,101211738487,3773396000105323967912179667320,37783490022612003590523,113022505341,102285087102,37783417958417406103936,2535592580064073812629827588482,170161387127468202615645079795671437702,470287788290532664729211272,470277161668759962972721546,67797605706495997883648211980384342414,308311653576219430936220047,309522645683402684265075088,105505788308,3763492480381354750471275680149,111948763542,301056475002715806500065688,309522645611327497235796378,309522645665370692764242331,309522645665357482517565852,3050424501049752422387882791325,37783526058004213338527,37192671763905632932257,83493163427,111950074276,4129922732009881355041239863717,102284038566,3773381483992414502928971338151,25151356591633120091278263918105002,2535592586410618522293267632555,2535609505025620494823520702894,284130628156466261864092079,82956292528,83493556657,9817300338970708342938067867996596,114095002037,284125610047548079492993463,295012731672674566863458744,10385831768338971542009828030419386,1881880445346907620353327534523,101211345341,2535609513438380752900200042943,297430878405763610013012416,3050428136091370625695795515841,2535609513438380695726400180674,24339961177118580650671964993720771,114094805444,3763492480381408740881655828933,302266581756288516842918342,3050406367162458202950262493640,309522645611314291016176073,555392668548685884668290331002590109766091,33650104160455031427533,3525793483219698919142050632142,36602664210315653419472,24501695552863879513411458949386705,24501695552863879513411458949485010,25475914766626949163754738743677396,3070237586602492414317411733975,24501695551654658545891650421952984,3723878398533908730519077163482,25151356598886822673028006196384219,24989077542822864908519858592584156,70456386216624323759461067773664432608,23041728506159402222755218484400609,111946928610,372358007887384040822149604,115170382309,3367340786149004507199608328678,3050356800613450062417428124135,3050356800613450082208637424104,23041411585044945912668983036088809,479948568225676996370371051,24989077512599129068293976579412460,479958604479581744309408238,400169500385016218778800623,70457359891139638563532955323616924146,115168023027,4248716608564269051576838656500,3060294170850303987673679401461,23041411575373539355751948296425974,4612246824929923576,3050424501049680358194627777018,116242682363,3080141115182015798610119889404,252571494288318726538666975333180150271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 154820416880948065055087835992768180647745339759401375237814396188046563308855215191557391339457823913167192319051782774228073426261800214132204571425492861991983392514916675978437969532546309473927251293188165848675199064968769215365039921263428442746668379797006063321779266298063646494794655191014315189146739776059951843929742553285042069235766606241178721101876916676819677620382574967440785976444149290683629613715741385446512055981219275950675795286504411728718880196040507239124066423611814175911327970043941424566999157967098650964956032144825067820460888198354583746104175790810664634814391724337062423849389179009699978687296941734998722626347210600654230265318222051411282010063632525969973176481395263910375703082615935268249117275307092347501975501535612862248229476543465276134649234671121950249254624831356461986414260478455237473668714594038114048880552049785631653095958633154008275538084902778136102502551292869468273390321769559388581709595151064202862056892767556015731577868486408319266694068467173003787528893752816524048797926653674189183014724558045792180757387318849709157272125089585576673444497748934735554678146751897944826602100642474856210077122371529517005390725666359805544080534568140547024870311973554735728252675464095560055112344236487376545293044679849779348434025715682414177137248047148048284886062909848787708053844336490135904923785672456784581586509185686728020194332833649301761527241970889119229159108449871128506078143739288782897727616652735740548472593737656917877161443928352010805641093409232427621656462057842445911798888930439653857493565686967084315293627772842227602651526927722750016708769708235903471256250662642730051550595764577288237612079972924373570870819227322853033065558656385741965162260073428676788388898756535578912916818751862569519678253014672197186989778837180694529657166621375665328125359957614754054642784152756775993855588557308171792615882270944677015932276953570609128881062411864289802043527147594739737512557471778971118010261536605969793698652206151356592183561484644366966423091800916337610695389884350728940430837732020314862385397448400579161960265881753642376979526546590325876307211057864026865868725836740782610486319006544904053219488903060580673371592660399611758289998787229168373713904643861281554115244688333790290213533343355023334799248870012533204301314657995413791264749034544492230009186280223943729414766656202575697483181503440273927178351161349412054814079260342941576141785018000469471044368764088373386992434901328900528204797921484781683853718583404590197448138531386711573334270025867296403813837659507215663082842756425431897126592245837790593312760363765218074086824342729550491092670140541816828009234769502723629091620105802733242944598256511173890659520800643647109108854673542667653952264410023443075707830576440867532898866617173205091938491945729523546771378310480091016275066449011638098906554296682388657640994609865796883902429525025293024500265525728968400310634871349819085395140969194694864580045433527363695074662573546965152674676081903966741819594543587992825107074129261399569141883072747688733780441517523495200029975935675524154510581492217437848287292254130364977743889234229188060234605779774306100828163039410097739344232589521473546039575998772814928345227467961076937135391307633309956247641526996942870374411387319701809044410885241252687213528426282750366575314148665288393037186850736714210984301754149045441785023693932102647514373528966073660865328770847318273813991147475764765014410523269261213207275987802678229775095455978130539702988064793463384737736588079806140607561287707361463706803183928319611117397945127435104399757554986334670922903171485958883133040899896385521313940381752115607733738916627793465821977265229344173051386795227028456927043133007485100719856246001354424334165438336141115271164140800971913141188523726701576902749610630508357650504643949410613703322559660417790947550619296835305125643605195402811413859115839686362364533452112183292329299624764870323436113338423640660967092162546599664069373111936391623463023902368235998733108733331198380057785577183957110525555882618451691335328841437089787208496210022164763375833872221419263656034862167515482122224864791113896579279667576881174783431297709413858208206760821600835429514241651506682154061342883391366148159977423462397893422404915052412190268533506050)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3773381483992360453135567295000,24015403004544226530929624579445276,1938453072505124126963317885607733932200509,22716853402797709424417319644860992,22717170333583424789525594194350657,2535607095586705494845100036674,115168154179,2535607095586705468456820970052,83492639302,27585315141253940271372237661835848,196735561062738976304148484872591249993,2773151319101256880726643184202,3723878398533908723922275439180,25475914766626949163759140548285010,309522350517419321306485332,2535534551182082505856134976086,2535602251470738844641315820120,22717170333583424735482398665904729,3080101211478870072072065389146,3060299007143878265344639767132,115169989213,4248750463800889492696113746526,3080135061402197639036995768928,84567298657,696981374102783336583550534367036677165666,25475914764209097614608468057952868,23041728506161468258095874416710245,84566577768,85080734083956028483959120700346536554,2773092081588683954088936247918,3060318349957280364977865233007,124241644672736649911964044204494490398138194072179,3763492480381408725488492253814,3109780340941191465814249509495,22717170333585490824875045145940600,3763492480381300654490599133817,162184964378319173067663356096038965882,113021063803,374776154674522877107835517,3070166259093691429063660081790,33650104151658132509313,2476177510334501825987165655682,114094019203,113020539524,249922448552422044946299815446302036616,24015571418791378817272311907095178,372366714822651027402134155,309522645737434884140307084,3000909317625070300434263118477,5397335743342004957008384139956039195459457678,28272869506508619188043898644645121742691792722659632223012217731901461137,421299991828212289917619468258906591533840795090715458307732968083,34831632655246777520789,231611126127957183462288211523912050903241565007962084736638308365204122931865,3050424501049698372594478256796,111949288093,374784861591768861665694367,3070233959382329738058779628192,454574557099129818909020835,3733767407458171298338078069412,374784271350003903954096806,189424401348636873194902144500269453999,489630011036498777707057841,3723878399124258614864468775604,9317956058027188911068416241286539404453251273538647954108,32470161148251430589118,454574999821002989960434368,379620269776376397172642497,116241961666,114096771779,23909826915584906826437,302267467254038449236808391,37487062855415949398728,33649779844097590301386,35420667275173707649740,26861378024972473799374,23909718829193849737936,166172485690399667443894345174160052947,34684040540910610682581,33059484033738884518615,2476113429001218344082526769880,4540129834176254682,23909772878986988360411,32321614270791040504541,23042055367062242498177918073967326,256314707179050564649095903,304684726309254859926180576,3724005336778040008708384887521,3109852876342722328979213030115,37191554706249824998117,37486702611429177889511,470287197922664710911759081,459410703171527897864082155,3723878398533872701722326569708,26861197825991664505582,680637185043761743939122031412482794525423,30506011840789780536690616122512112,33060384698677232177906,270826834600862953365213939,374785156793719442012574453,421299188261110444344671115977502677742861844979797329794602799862,468280382616925646485327670351186534470392,421300192842632296295466762189778741439818595670599543832852730618,421300192818097400403076856953499947959344554988604324999362155259,421297380676519947170094658519838350924790141133365205111900377852,127330231016534486701560997065905130126564603156583259261173107833468197912372732956152573,51428270737485646910585642488550217418417139835521703447794430,51427657670423073676114120833377477722394106274450643671225087,51427902869707785519728871077151440067768641991872819214848768,51427510547859457323588225717357614087629901961426122929246977,421297581396640939651289031516491183066499984032020010800400732930,421299188334685198641564573478583524229102506235013793593236034307,51428246148714055359060890316146972812756187126223822352454404,3451282953047354517914501240528280119930999658236771763905428175360773,51427510505950166497885053527550263054789616634537518423773958,421295371636114803770666960259993766645804519770635332827124503303,28272909946428218007808122143377301459305149904971169285049031119338377992,421299991901772074782163848427409363707046319746391202050496795405,421299188261110444345563173012023293090469121993152457858289144591,3763492480381408751883483222801,32174472690159508329234,30108185147923100734227,32173968282603196322580,32174472685761461818133,27451601799733551108886,34535655966782998516503,33945288098829449794328,34535439789602838221593,34535655966783267246874,27451890065298370401051,34535655962384952005404,29517817271173190390557,31584104809011551474462,309522645737445879256584991,33945288085635041661728,406215605132538870822867745,336094069753274360757031714,319167042135229309839872803,423142632894712303955415844,308303831273901293110203173,253902021312832249476518694,372364058473490014717514535,454574999821002981101966120,1198400920284492276967687263017,1267801729533547841065361478442,3723878398533872686328894493483,3109856503562975099229216084780,35049271596843900279592537636475693,67796956609947007405797159546214552366,493256788495342665231176495,493257378863210619048629040,483583611051007752809288497,488421675800973269150012210,4278468282136083506145896502067,4090296556919147956344774660917,4090301392622498481251604566839,4090296559280619463344416559929,4090301396164705704361229620027,115168219964,4248692427096181505826641580862,4129886453165805148516367045440,4129915476241102157048018441026,113023030083,475112864947218479671546693,475123491568991181428036423,106577564488,106579530569,484794898125908214825685835,489630601404366731524510541,109800559438,109799248719,109798986576,51427755750139150773044348258750612133226920281847194455020369,51427755750139150773044348258750532905064406017509600911070034,51427755750139150773044348258750394255780006054918812209156947,51427755750139150773044348258750691361389434546184787998970708,51427755750139150773044348258750324925091847747101061336634197,51427755750139150773044348258750473483942520319256405753107286,51427755750139150773044348258750493290983148885340804139094871,51427755750139150773044348258750770589551948810522381542921048,51427755750139150773044348258750414062820634621003210595144537,51427755750139150773044348258750324925091848215501814084047706,51427755750139150773044348258750324925091847765141851346998107,421296175105139923132779300935685257984310174768937304342771176284,421296175105139923132779300935686556058524808475844447964922549085,421296175105139926056273219218437752874547401253100795011215037278,51428246178645974266952669627980638953839702502343151901905759,421296175105139923132779300935684122169372370275393563296430297952,421296175105139923132779300938345661087201957075195715783234589537,51427755750139150773044348258750324925091848521746588745241442,51427902899644820307848397358246557284582571904779782775018339,421299790960956756447307384101894309019207840455133947780335047524,421296175105139923132779300935686393799247979262481051988865749861,421296175105139923132779300935684771206479687128847129608471712614,30255578934535570723687,34682797512225863111528,4863988760683451243,4863953572553266030,6277772272711649662639942646966373826600768585674976564081,6277772272711649662629307687185156695123994388146661790580,6277772272711649662639941511151436022107224844628904547191,309522645737428285192541049,3451284597949457225024805004047305199215216302292981737035727180305277,421294165672377008425749813843132205463608575027826266691676836738,166173459780896683451945461498086232963,51427657670423073676114120833377804538564477614843217040020359,3723878398533530386369204687752,3070237586602510439716138193801,421294166138270620818355563149482974725781402153389601599683203979,2060145022143449308805405610892,2525695107773648276458404778896,37487134913011061199762,421296175105098014938481233730728401323069020614915664789587792787,35421027508164826239892,4090300178973663786233016554389,252573927969500865507000674673435218839,231610021632804523140517917927166096570080967891661944578330855733492785353624,2525699944067294602927847084953,249913038346299138246847887147439756188,28272707718851824614822197233724662518693991106029402710575644526727041950,295011698492852656843920288,696978715322273227600782983254887592301474,287752387290192760381084579,35569592490168375710629,2476164203885642158507327034278,2525624985795799388758018593705,28272707718848208391176503653620018174903672873416845144745508387830010794,28272990836142854035983048410183935041694160678902137357675207265736364971,2476167837747515523384649094060,264782796933714012697236398,308303831273901288814613423,34978161647371867460528,411048357058066173695497138,208709403989753979929430320979849417651,3763492480381300689674970960820,277154422952952319775224271699651990455,2535592580064181918812093322168,309522645611320888086336441,309522645611320888891642810,277153449070441320806481346283101098941,277153854956322717085961296525457658815,91546620864,3723869935315049428410483610561,77103986340849304360926145442464535490,3060335275214119078536250463171,85080409565416876133923917786426348488,25151386309447765522154606459917257,2387036148572477422148150039499,83084944444126711705341313534976758735,696978715322273223973710376501422668944337,3070237585569438710798272664532,28485213877015359722455,80426731772140226843980076709401564122,25151356591633120091309052928168923,277153449228916991009379161167478526941,28484961778804815500255,24015571418791378763220315990954978,24339961177118137820708011818652644,3109856503120181183861853426664,24989077562165678022353925388538857,10385831797359241744817104956593131,309520579431788082558931948,4159633292952730481638818845677,51427510547860553449816223894546266851254439173690864878654446,392916535835196397548016623,23041728506159402222755218484007920,3921925832277013384419533460466,80427868072397680304756257846635303926,82955899895,3060299007143878265346250642424,61149356139072222536005628373580256249,82955768826,33649959783549092664316,51427829339858858878927774328637873061560705918452332850222078,309522350553483311287505919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 66069033289118264850531217314598430876692987055979839585703083370190949362290553190730003895194566516985207985957828029122418168064351376361814758445332736543194522829404982966736205358956153616854445817628758629470595560342200681609819589443693805655686363573023228009179255221740564697275573201683816124528485961456944778426693180396668104708776272259028732833671877613664228700335039541255562259648358207011876035244496275564978695197929349200306473308206209543557511447969282029643116305118326881472443652094469761716842439797313710809711980412253782655494510714606424969808075452263180247856905987282487080408589052735356871664272923471492148930471965237209119506897150884923894229979701856700239243934097050774029612512890854481729098864028616139541811256408176348661105628894879975645890610514639797954285433720240314160199634958944189012205811467006348821950874662356300486675046893919561349226621178861177694576451807954557534431225551275545206344177378413685459978411125559229654443758864388759776136222979955231609596227852757991643170569508505026967237100244507658451558347171566058310211985375856902747056385413448660403248364421333771239926469352075154218136085422145398684259599321179228733442407721725391710501143772753884436155238823443412768649203499895134695463516231128954202249791774972134674339637486545174446138783741658389529400903322197939359283241974171315507599362292563135320520689262142929042099742165120271543549860163502927583705911313189555356767278448200165613268354015702622191888518690507932993426777559113930146200156837778126491539464385667947105747641873911942385462753603080693417079441043746896387831688378247290872488376480292708573898512519164314416132177971399487565138790492557939078290834056215315276258759632471759751368159819156035032270038934909762146989600775075259233992137249432105974209717092204510200824180202175560625956917370086772168937013205686879199648488317245691694066729025734781611323378228044318288510424276681512442658976002028080978735682739886912773112971097513633129840646696790749889120543844818792756326419892704118470536970494352255383767039367820720758515534548483806702301426106904843276744162943618682859892640575133405545944890670638166304531840435148900746084747764127255938444981466374456984695289270228777920213669155939327224645701266554351887242401013897659305792108271131571939385744200435681228813642502901224108168528098945971489158509075136471434783049956391599792273873364318395907681368871663343869395348626341842878953312834291296268659673586263296086191882154919967510477931142642123097088269622238787653335547177701470468983051670245344642791309359701431560391375122020728560851375503263969955822543689943703567846781767393966303306739082330059534620605341637561605972297579693942792597531498280119362572476816310876690517060097760630917455857849206042471951132472294301559128855606299570810994146875789390058169436738436646462114867556876078866609207824609696361782325373874214936880346859223296308444491258932726167471810232518620852106248231921258963258962757491272042195789201398513918163291332707376474437379448516474141118547384495989034696402257812841733698109292715840492658711522796511692739626979051236012364424214369342979961255634181960893642638397697288391236572566339888915355692634855127658597267828744577586117240665736630836969719188035849680195026978952075951886294183588775285168901323749049796687617599775921208688312218574461260147671270361177637578922151837148888804305364431391912810129677204200739359809593704188566738386545092164580620616717701093286651196317241994206621532762408737488776490456121291812207275592525574995642772446202857543405525818995939207596590766859250992881694194297455335154304438209100800917241229579831639615734648998919271264003653938944286981548337019081756240360444180532808198552782695485076904147813346890310715621639891476640441591857984441563237412214735420239382767942178890130358580685613998707589808)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37783490024808610927616,299847992139194520522986497,80426732138609165279380033112810230792,309522350535433726526886921,9898816217095866442381053704082444,3060328028448395935792596390926,307100218566825491315856400,256317657991490438823842833,270824768043038771034100754,27599608148458812937236,19148892559436573398894741836928021,3050424501049698372588841571351,470287197976725500236960793,4549874753373461475668332866597104210155803677,3724005335744968292979558847518,1125473186273193690495435806302118689965776031868654626,3451287888958547314579506061797266769379220108013019646694337241060388,287759176754973586400646181,2069121502376488532258625379062502541661224,37045314008291889779754,5397357526731373475494443725714463767805498411,295012731672674566862410796,696981374102783328122250460749541778822197,696981374102783328121069797064632454517815,231611125993132763741206841986312143982374721083089956387112032323696847655992,275662537807290264305570874,3451241805188112467992442244616840734490674293216352035569381455860798,34831632655242214118464,277154422952952319775224271699652514883,35126023839124121130054,32764840562511371801672,3377240671421038765167847543881,3451292826677398306431190397863994513187123302278049207056050961683530,309522645611320887280112715,1897365582356217048987715376746872586187049899099155161238235113801312486401414228,85080409585228759254296400410623382617,295010370201167567220511834,309522645467170511610942555,309522645467163914541175900,25151356650877569018342764038394980,3109856503562993133419739550821,10225193418219527299371861103900852836386578946086748230777,28042438110221288936571,507767735956113064852329596,3451292826677496407097893287526753682764807449677962431990491029345406,231612340929677324151007319523424968627297417988692382577288262813279836869762,680641837260320210849177688211651086849157,227305653569584767202825354,231611788709083156073640091576871796837043275001491144932284506454858079835278,3451292826677520891103202271564226411058835691997787571365375565010063,9817686570217893435538939128550545,2535609511666448367960056042642,680641835962245996215470781043838336504981,373576969978889226459944087,696981373615926269470915442552304879703194,337305357765055501694080157,67797605706495997293460516603259196574,37192905966481298560160,25231862298595339648673559995782306,2337464144601255746696218023075,85080734133492979066594167933251490994,51428270710547248419064783866823739315243091772661202766697651,2416720116099134423836301366452,85080734113695610434880810926969328823,231611125993132765147351232403065143298441223274961972076120090936403263657144,2535592586705766442870347633849,3836152894397205858900489783390719197829010618,24015403004543931401038843736167611,362693684952231313743910077,290175255524937218701300926,2357324384901914691888170341567,123626479682905264308842688850356737217,3050424501049752422387882267843,696981373615817302942164531988236096935109,3060338901548675894280029443271,9817280525885007812789975659812041,290175255597023407560463562,24339961175909212001093382643946699,309522350427382521721099468,28272909954657348149327135494113135691635104480179024435805613465394910417,454574999820996384031806675,3892234614885201898028365321429,4143813095423579350,3050424501049698372593137063128,24988522910625383073479552463049945,51427510547859457189783754526173875238415592325535953893364954,4050661917871631396599383659740,3050424501049698372587767829725,24989077562165678022353925388408030,15543241090884673940789505706778388516073886402981099310551262022947474705673895187679,24989127097901136785827552086332640,304682366206947704148235490,304682365954746121257391332,23041728536384761700718761183352037,188758245887610907264672341348112569575,3763488853161210035830299432169,231611457276965639420693186339172359195358036847172868350885176120283648398574,421299188530856600493811362105157868290491693528709422632129172720,20365421138231644363140675460994291,421300192842632296295198984464018824260796707180927151965121451252,3451292826476629115644366885355743772694068591016099567078916395799802,4129890079943263992403891164411,2535609513438380730910772794620,3451292827280049097917650440922148553022918435382848345966255159547134,374785156793719442013099264,10385792168764824173152388099904771,421300393979562135568436107532042456144299780560836817056368071940,421299188653444271140732797492202029282476467977811106220726981897,3070240004454149668973682398474,67798741600669224645452894423341995276,27599554059083795338510,24989166711981803550128392893142289,24339485793635942417321298967958802,24339485792427016597706669793252627,308304569161698432016258325,1897363773988354079869696370578140904056679749054353652669121104582643260968572185,302267613945190947774338330,20284568800803837126079475362960669,224882634734066326877934878,295009779797257610433041696,24989127097901136677734560738088225,1897351107351089569372277614090082212710873076531208261909695446226802475434677541,577178715886279451109385750502753301632295,309522645683402684265076010,2387036148129485328603557598507,3050435381382074904257051628844,3050435381382074908655903446317,309522645521213711166444972,229723357652873638582654389,20771713137714582828477245588116946,51428246148714055180540590529059517668920939085108093243004378,421299992220591012581586260745831087340923950565485542069760857565,51427510458053834036330075282081978355055448423137240138290682,3070233959825051595825124316667,309522350427382521722148348,421294165672377008425214557846742537681807806948714829788845348350,2060145022143431281212756727295]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1960299266899669265239273178506574125837781961126833000595386478349652018890616165194515178857963823877354750625535972580537119907686473350435535272869691474480024744051172949950624864721508889623566618052846917882557303565026387336546644930140899188612505806586449273228242225135904541916663742846123558084573620762072676852696070635194939456171641857772422632428611152109423918273161910592411089607442835811942077736851943296281655137061000512471337727649810772197115698851761126252266514653247388293934980666091931804348790067234938829534134747317290826230246659450837414687019516723367642247738619501234730282177770063058708550441470100841424587411001241663368196959766639116609434565239535801838429249062519005907855640377396130916652159190857052438514352450515630377988650685333591215258008995869701000644803984862086928865108170769966479105675695611894527583542921698255698443805195166458248296578087332336687112168449277730591545879774995879370646843807726130304531110739873729819681376210652383848203161035870997309290177006201770267693378645156062512030338426116997626261231611555798954954801373426554282967843536136512073586898669603591676469417255000430860340413532361399309380407914856729885619136826524227063026366664358101218802842965215481538088965313950116660751609401107360894371622116412917964867492067193154739077757173215874858793067075783398485026012614538004813848279231551668934243188361777412573921654955622275688231864254936211101548832513212831508556469895563192524555075595973457281593593864586981943592149411299990389870898056762289660903512983864398571598428767790760669799521859066324356028955054199509327160872124732978854036924151646233378549063238915032958577619679738662559109437444258155057464597971549209897393296912486827272506096185138295539372220639759129827452095438176132428173805115092822366055179338250824469520227616734224465012573352422658157579074723304110160802888812517678864635257714409708644722319576306954380082601188142893665699813124284230964323341349130270966774940997918116290938008265812198231840660600000153980186628877170476819173475058163424327900323809259992204548777762127571228123026707619058449441130422759001785191135743290089585643372823985653748893045188414136166553512440389680436457007839726616070627182428550488653863495307113024969650205007532555650928575288033002710339185383275654803877848889604789262347936305731715443474165826620466268413822305880296956909444607872812852355903828553323119183810776815186652645084611973039328081884295326050885475811971409996618654067033024144811644999529852178097053828201019158421355526855122824211470460054070263016070117420799804598065613894640282519068164332333530655726596059286457483193170429363675658739572630890144238891241638971588325244332624927257602158152518074052057783070105667111324334128848835119299702193463937160233732408533937211239275047542777180895499848517199893514890025745413645175743971287033045413629874195973554647083179215440598327023286455914839078927394650004690897375289088643315150241003142959682902668975905223195155148951925381837787940225277154752808557808945437324534742618937072010666567089551730878900746868052437102095838972752927911962172916171003569945858416466708210803502104164038865177566271137373530337199024312051352523202486383146935699989028562034646288123465162770833104090612084219071406951128645282233292764459251763250293)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309522350373323924439930370,44214974365898902536844484252674918008472383723012,2535609513438380704522493203973,309522645521213711166445062,3050406367162404153156858975752,3050387024349290319090063021577,3050387024349290319090063152651,11151712112846314364934975364545932863846323726,262368634679266714182948367,3367345621852282959114673985040,19554233678300153756698561294374417,23041778062448813709110373809427986,2416724952687964710671736804883,23041728506159402168703226862933525,479958309151519384916858391,302264220284781517201020440,421300193161385380657720449076843721151611137969460902189610210845,31288416254140858668574,362686601186334227162306080,302267762492004611255801378,35049241881443712377145271124760099,275657520292902210743572004,3351078359224915494,3070237586602492420919582201383,3070166259093691409269766526509,36158464879360094443055,36159653829664943248945,295010370201167567222085170,26861197825991664899636,284125314881608709078586936,24014927624686742370886763183380026,357850307612056555664676412,3723878398533872664338930374206,37783490022612004640321,459410703171492704633394757,421299991999890702610540553804498208571820616252564070909495645767,3070196483124643542324197758537,10385792160306032874741118528525904,34978125583382422361681,27585225986602111447124855753578067,307088411101201899805120084,249915471938314533914389743569137833557,478752777568851908727477847,34388009943404070901336,3050424501049698376993330566745,33060384707474399073887,2535609513438380711118757664352,421300393734362845010541374638222109294457992944312752073341834850,3109856503120181183866148918884,12489468219446551586240681779738439122672031342,411053226980487224038823537,24339961177119318538453712347698804,251485055405562098671294072,374188634443265696016867468384467647341265594469389965,9817557829289806056218067437393566,22717170333583424771511195684869792,3050430544645670673623737472674,555392667169343382335576779598782557099684,3882326258719940343936451810982,35422018535405181605544,3050406367162404153155515979433,25069612924076629232932020250252971,39881383658228796870685496806610441901,3060255481682175350000681490094,37340624060618604418735,2535592580064181927614629713585,421297581494705686296750535484272555685552871288903432528523597490,421300393734395782874547587522679347029481877651199531397434742452,421299991901787042752297637356152149453921632361700322351678133941,421297581445680796958060816462366034496440175619552663622340482744,421294165672377008425214508842758631077206778540511841963522037433,3451278015931227928228014971155818263888570607656471573526077621835450,308308554216915279507199675,308303831273890294772242108,379621155166037737070302909,372357417537512892522469054,309522645611327484350404287,309522645611279105838257856,459410703171527889005483715,308311652477198167364376262,372367600176287969400624839,308311652801468337530279625,454574999820965605759784650,251485055405562098671163083,2971186666095715317053902722764,1267801730861713414372449490637,3109852876490368361153159927502,2931588307957733810748174931663,3050430545678850488933465331408,421300393709842924395169171120957702827015504250291083159572223697,3050430545678742395942117086930,4129922732009214690340228732628,3050424504739029172934121658070,1238086335249071865143640233687,23122858178429835316226752189699800,10385792168764086267347447485273817,33831970449157917228006705197618906,10142205132339686487468421257008859,231610794817169299035344957811425416194885024320961283388290465164017666004700,10385792185696870026159227760056029,33832327020622881016240913838642910,23041778062452503310179474363815648,10385831800987052239343518724789985,15091123008167146522075523541243618,28272990826268219729476647409586594018953932463609878589814629721093084901,10385792185695245956060604315506407,10385792185695836269885367168308969,25070296340730316931745904729921258,85080409565416877166995646704291878635,83086161774936595842370646887915394796,85080734143368688774363780433075672813,85080734004719403193737504735049455342,83083646350101410149633312073175144175,85080734083962073113039159651401111280,57163132643667681455728475384666265329,70456386216586847059251190246918002418,1248192555934793988723529972610682611881254232887858931,305890702577699229794440948,1198451699891823006217954694903,2416744297419774144188359546616,28272640323922072022073804928034364158556705829654327584885940764759987963,421299991901787042752297637356152149741129767434235061884504938237,1897358344798378667827681182044955898877974844560930936502547779939603342657754878,305886274800611404637607679,231612230407364440821862196689243576323701692877838033469183746063988318705409,3451289536271081575068354737265506804858733167291479294501876610799363,2535607095586705494857716995844,421299991901772075878290076425588256369424786096453824494672189189,2505820363166608626792581732102,281713808976379604833343240,421295170842440009811605605532252798026304422459667400870283089673,204719610611981313057817560680578193162,25232387252879811866067955029776139,430393531643407235837728525,19797890041790804217986280237176592,3451261559479240609519667611055797265934238104506299443318258326738706,3070233967941727076852239111955,372367009952535204732901141,1938418523693103515270380496212275793893147,1065605694123323202886403400936096342299163153603368735,231611125993132763942147699208822436641969652883265178859660018816063372171042,2525695107773648283055474546467,3451289533056715079005138683976962801577236688939313367453936324089637,1238086333625308026694462641968,2535609505025620470633995999025,37783489987422799664948,28272990836142050517906095099820644374871906581279405222406948549473244982,299849025319003227543574327,28272788598688209843095887654888275796081293664677660552467997872582727482,28272990826265808292465499311594087411016461337555151544682939149886330690,30911541116865416832086569659438915,23041778062448813961316353404704580,3050356800170584100455439963973,64474454409112587928727811650118031175,12489468219446551586240669383094060631120582472,309522350535486500937537354,10385792183276066169276841876657997,24339485790008722218605243905120078,2535609513880958484486842881871,28272909938199691007554007078736343376996661540695951539995880846078678864,631635859755516942799583328910709858899793,421297581494705686296750535484272555685549243182990784957760051027,309522645737434879845341012,20771713137710154799146068446353239,3451241805188112453022646348829401316664621002884502380268688604305240,32322569069099636365145,249913038346299138246847882733287085914,275666374063410497268651867,275668145167014355499390812,1219687655697913801812775219844025464526686,9991784767847217667813165390466254338471368545,291385954105731089848112996,17663899846303076964073697593491385225784399718,309522645665377289028507495,2535609513290770771524779251560,423142632894712304760723305,170161873994442464408766289841082013547,3050424501049698372592063321965,1916655063575693999305181991629208116860785,3109856503267827194048520460146,156867727846904409282862984399556024179,20122061929921252018739046788339572,2535534550886916610472092866421,83492837238,2535607095586705494845100038007,1897363773104633965023874052157750188682498008670229318576666574174250475558180729,279811905220486822755186775288039217030,61151384419650298246720488980674385803,2337496788550188630651542083471,151133585647605209121986502,28272963838339336659841060454411585623564848118436565685739316435025762280,766329623133746300032209295793604845149941103853934575,1897340247535481110783665705242594968598051396297378431780577720080964130468894719]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 194137809402927983126750035185196015533308996392267567607292957347149800016800008228990666897300280523496068416972009752053440720050947487870197384010681712747177516420979933984242584035820119593537707994740639164280073121335508406293197677736635693488391402577197950374061541461381773305773837403106276417154400264797557526255209033372982468726471580683769020282244879109351949403770511404123757403954331600084153136481232669721793399692950280196412918210047829473897386186960435224021373424934872064824235656624904072763325083632540892033619686106247305931111246028286364696953176551030461472905114953402684524807808643099076626780240273527832501349556341733170044657101893777026328712998662591599518330948975182731918874663860169803913604392150148231695372484641113838669526904838684401891808239254876059822874807100391862686350234261431188718900188607965668734739253030186513984577307743107599554128457702686574419972852654857559812796305747862488249655088446379914729786468280519911635272086804792758069235264567443576181512365579664501287692538606571803421320133226405467326218654082871698428675432497696473910865529542846685144702679624068004256184401022274276550004707224442696074220267702283691634988209554204713881566134392492038832030595820522213501114465579268104330274280468139556093276060800356487483413601383814727009591822520861791144989484509617668305435466574814828085174997155327340422472624057914200744767696572793688298162465030126762006289902451923884784506909728056793519321595045734428319054703921725155312732061408928691765606675538435886589310659150849852444739048007227239291168008141855149403620782413470942329462258319960194192055617870232897492747442725975403496301138962480977256283541375118092334553773256914158770835810307811769466518267671286417671668323004170957893873040016374293136573162623450369629336641473711267205062544215908861109590553858523543722987798156669357237566707412888622097308667694518455179272255145238901855946248863023323207299606605668329905815184649027875213718940463534238427549785336388249406968419386723377529762316444507287863836531972774677596428367328563164768949811108294051778064387826132386016542447017741790308911886621719488764749833767992785989474723831020283192232365979423983493357696642629876280847230123661826297009192256080152281880032294478793154961373639676912119190604726355051078526795800555429775139983476053616664080498873672046792863850742575911716198111842220099717791950844366151845186207947760594300160666179607102488568944801223574079977039894858313204604649767043968338723584576483660458990764812474129465138916202631398566169300984425546342945337327627101663864209186607429418833871046613302799358058882126169651078802141515113123126047208843786380841531690411593386171827485773416485262497236401271252099621096781858971839439419489089726088787903430011458802222896623423226935505473835160383804770867216201257691527005047552691606104287043895372968140513924711135352845940833638594600354246987186000726839156172961029889183167949822423048102197558332278454122501185977906437724542153608686521367590153768488007992749068359947060604707085718110174419944640264437445443999527126378875383514829170034597585869816262750980082531791221072345249280864064318823331198627014796673379711867164301192195390994262015973711377770096215321096552579797527637336432921931102411488063761633143385923238158126708250931814211211236522820256086077845984962321887976039546968316038832159100962738775093831142253207816661438867551984814275326383606967567326610342655347987389087789778011300506724329628197157672788941722481675881274020523636180706408233600796617812388078551158)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309522350535453511024809996,2535609512110035015828619401283,309521760167611957567559779,309522645521213707139389540,3070273863084070169973710461051,3763488853161210035821708482684,4278471909355921905637561997449,309522350535468915193944204,309522645665370679878850716,3451292827280122693623668495076723201919218770087363983721456873674933,20771713134087657849712969605028065,2535609505025620501427033479459,6277772272711649662643931142081746828985158725003066579237,7133802972878182694,94767847719,24015403004544226639022612706072873,3451289534463104635785548216766449326648595448706171911291913703954731,421299992245051070820867222044179773956540932316346782798622660909,421299991582920204235373627311580528572052953249948717541850257716,3050406366572054293003138373942,302267909093096127127165239,15543011307810661192136630776019806446223515929338019266747087208399872411875116456249,186764728412490822348797029350302685499,3367314186239072009213235206460,30507002271402862945360364774398269,186099789826681371665669014852393802049,3050406367162404153156858845506,85080409377227021309897257387905947976,3050406367162458202950262364490,3723878398533872686337485445453,3070237586159788581946303748430,231611126074020833475058729061303951159071275051816199901013465021151963945297,3109815400085126236027799542098,3109815400085126236027799640403,3050387024349236269293706844501,4558194811560859991,309522350517454505678575962,34683914569881133914459,3050356800613450073412544403804,35445518505226789173772000868450691403577003546997,12549966909867353061870445698770288092956666695328361511346826046101918858166822283737950941485430,28272963858093627787991570433413566583120675530300858273039856098985548160,421300193161376399364649809651905092543466596851629876859657689474,3451289533056715078997830952750183873811580721704630427913285064890757,28272990839433260475284111269436202191215035517876526498519709972058511750,15543241090886109733213870195892009007041767651637105828215571572424587836411037522312,3723878398533530359980925163913,15543159565112219595685840709501392089315791404292739813299030107463785283692968974733,85080409377227021162323304798229535124,9991724866846846210590173057831132246779533732,28042221911050895464881,421299991975361794490760375474426396228672702223715433279770237366,51428221676680637304714113024302230932207513640908433247869370,1393961414839543386097941599321532872497596,1393961414839523571803462895584387024263613,3451292827882724460220789848404958986547154746033190106390004186913214,1897368297558484285443525803288078193409173560137198703575179393891139703337294293,231612341010568683286962286882878109285236625940531027697418403281889536154080,70000467978405622061199321398116644567556104363694177855139210283458151703552927234981773613747575268,1897366487975738708118700081974012856520618377454709227920379688816957156341225971,1043088257840829468040416435066574281660052071962892890350263217994872007108145368833522047487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 123201970490054399750218213098097990887270241022713339325988809246765119511748672239621154699085703919622509687229413781731968380052366184445388230493698878380715845228033439130867884485527424492301816522207920915494116302439637103229937784085354383853251905436567113192406300387953264117648945611713981478948723938566787946493477853334932590009335259483827456193297287604236201640467351405175709272149795899374672416769463868361702697999302215665469311274908229343449318383428130238193089715456774507837298187194185186243653935092073396010221532018268463623189054382870370492913830369576794972680711675009780262348591402727338999779994283618225826557545462645664576390575541600005046040790797371433120880685104473447018755474050697349454164380889463153811795061801084255867430203739853942783351580488511129823261173712639702412838689317258300713381438280174328373096655374021437168994939617569219223580195841662387695521692755641498505152907058480520077918220491060925840462676385802504852435882149321592526292379011711605784205437859405080145908940982629160621700342036633080635395511471053747423784154445310173591816829566177862180424404212083896906214059376393247990655578790727962642622825301314024746501303319100788609841751589532663523624427747410676081094364756748221999797107115409823475075691688162780619393366964186300399404433273048220614007333633038116301456953591094708660687373043836322798028960231425040986510941060394456186090691366418477264901726084526767418457661825052492747269601135712415891183541341164704319302542284881552057922037192177009525440116300728308222566804733605017335570169450304060209751816170335869751405678548048324475905306636494137626336229480403970813599254516403080790046500911508248683182535443767988645235447232868776221006939434567750140375029452467553424401555294643354871783459913338422017623569429225832905679971659247980441750116658119256396037245588615894636034307969827375037484151253254047836929295964476799987311890401998535220916838887599046524431271544496091424584372211298922312865289368042409870247167460380682575146068669224967880034283346554445436990459487629874667057603099831946832769519676653624052138804714156762093200557662993444370735479524895551510948097719245955669727355436141881488707500897571692152291021356236842160940388252885433888832929003229941966466733579397339934754099759718709437400816841683989839984238973429229955932662894350477641391112515320048235347979995863559772237431456562002548055635957563636389725277913007134352747344964347131550863545045535390841920050044686183829726613715334437730165579263280079133227375967989139577259731505951768804922735884107268466137654805512278053125316817995542417219985055337018452473804016320345386546314180533176721805971464825140354811469452792462596036339611838106551528765088858632485729668287010077618917512694515831680147084946707164895548663628862593713143911222600138876337013606335979725155304410783517329946592861550973167060794635527707255825197842846183267854341624373111367932862227437426298753271781671952)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2822606057120726298712267987655,3451289533458449506252401485865881747461859550849271943728574485142219,15543011307810661192136630776019806446224229596744504438077645420990039042128353565388,43401632270424253207842770796992895025107170716091328322295039535635110605,42959920504229657125446946421807165396150299741872423582764637985311955662,44285055802813445372634419547364354283020912664529137801355842636281420495,45058051393653988516827112203939381133695437394358041611797066387054041808,43732916095070200269639639078382192246824824471701327393205861736084576977,44285055802813445372634419547364354283020913189474958317618863673988520658,44726767569008041455030243922550083911977784163693863057149265224311675603,43401632270424253207842770796992895025107171241037148838558060573342210772,45168479335202637537426068297735813540934654612966947280416645736927730389,43843344036618849290238595172178624654064041690310233061825441085958265558,358260048650815080608887923330106918885988962315675142479824561183091701226199,13918333604754186083404756479285157416374122374643483215420209980851826353472072947634359851227864,43401632270424253207842770796992895027766357458793178956958341699067615961,15543011307810661192136630776019806446224408024484164490521393026818921887809587518170,45168479335202637537426068297735813540934655088350430508999854356575754971,1897340247535481102555741061525855279080019034343019949837131977477897223711890140,15543011307810661192136630776019806446224408089826355118860301978960091476517397404383,43732916095070200269639639078382192248154782693638589206653658588458687200,102809328925633356282842691164326200057501817159769672120886414076329707020817166866336449791497804516,127328348633584936485983279317154352514125557232759404663603548445978675658814751821208293,97341202113675826471911435596532119675942895619281732426525195417690677409585702377657290821371828966,15543011307810661192136630776019806446224229553173073808664014980917887634112201923303,196959065954120722795520870041842819984907343412985819926235236482917305312837162591230696,183777976978065778931407593,28272707718845998728748038031977195249561729024397305498638928978326854378,3525799527258447132141183703787,3367337155829698736953710189293,30507002271410832065039536137476846,15543011307810661192136630776019806446224229596744502896495664836473011192801102338800,33102090922442304257551995165154033,61151384419650298246720495578549459699,28272990798286003810480855121337409766723944342876129384208546463958866676,1916702915783829464412121803398435084114678,658851137381501042017714165458304762813184,85858135808565013868955798904164607507837952490932700207123997716109655018129242298013489849396566785,3109849250008075445639590812419,32911838045551578389252,10385792160306032856728919042071301,30505942512520507732433790361705222,3060305056791571720208559119111,631625222361400860412625312357990850501384,1897340247535481102555741061525855279080106153940760599981173017630282434679610121,25069929847608789446143348895849226,45168479335202637537426068297735813540934654612979037571630466756700740370,3451269786198558181449589247407747271498359595230941246184713121340179,1709784646780773366659653855012436197448468,372361697218184384223157013,642511599809138600658772494793726065515286,3080108465919231488580385446679,31732093114755835894552,85080409377196797426483078911920741145,4040782583748739252703300098844,10385792160306032874743317551553310,3367314185206000234111855008543,156867889680276666048048673754070784800,3451269786198558181449588712162635926723945145208566799864121489529633,5351970707595074376249828512228836017341801964149198371804864219126563,23041778053986333115929757148322596,64474454409112587928980013229250779943,3070215825937757376390993779497,274490611761449387114373338842778409773,274490611761449387114373297056504290096,37635321559668350360372,309522645611279106643565378,304684728327017046973356868,1851221156783989188807646457891859437591442,28272734687026416163946517053692641418176333457728536316888209976674130835,28272990824620303735144293634814516663508873423199831950533294535591500698,1897368297006331097726947124973398563953180254754107618741224390396717087901785010,31436620943808122166196,85080734133488140559410610212701117374,3763492480381300654490329717695,144901268014102835470890397018098179008,631603954388920033909855359428586725710785,2535602251470738818253036755912,231609911204879429537119588855042524195264924996620490753646183895335344970701,1897368297116759039276601241982772765260632998931484111824425466640612408718957519,28272788618438281876061007636615237647608174799122117355990648106934770640,8544926032365557450538675408956843433924157334949130399189872032879013518033089645309480403901420,10385831787687244820025515302493167,17000250175272245981285108329827450330409972150528185560664908552512852117747575331835,5211456054057787040524657809191364377267605824168625301401951582156661597722244384484948453118252976192494591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10401015465504226083935421458445014281171810125603685130116768501869187500084590390468202820064175242301258188731349522247854437170659920029189551781255352485185428972170078164462578893928028107930567643088711736853125494058280274008246386238122930141989977024642259234573886462582564366090432388935616647975823645555962135111410466284925561689111828569316904072925565233934862156279767695536792232355319436004733254054674944220512755818898216673014932210057647153412950665921522531753199847115549141591330109653986031072870870414391865075002943386205857151920535242501838969623716911775230548337123240942479237786634700831367130753464956135583161866708349899674025713674530712248608225659311030095883096462378029485967645557507993837555380376825219835505021436463556283797592963930460744682241989262700833710135817145342888397229766784884818529257442463389470333389789537026058861070128679835838397637670963521223600132903071274026874629384903904063023473476788225528043361167367999283821451533009157886380672273382511931508042393770457792888575850097522983377776678376458405897970025390655804609448194611359016446236971509009101025280404810838707235042355205922999749352515552395800854960664301497215027502351276426795646532722422971100929730863782703952908182286852744820489979073777476207772067664640427755073302378191361020093832219592224821963487641905833676966694220110984809770976570778158643796353090619466502380102638390706093431799640064928645276465463470929307456074085320334516674880112881408309880296767816130034526383469726228590658219062208271509101504394238651537814216324856753586490727531156837557415805915913170054214303986070619972246808594699949546572555553972819127012234548868877486646739347534645510130022645388770164633277470301502583850722451703322883416385313576492457179664745384184948946482066743536874881078483777478220247588796601265422537727265869146071334287384926628126833441073061724374118638307702178573573067720123091342217019406019880305014662965058868135005930202503230527735950524598717866737054251946910307591247946425999549463889113384483904715580135450605921459845667960832930937931080389939214456189720892001526673539404228331585404285397190418098457239892241031206945736691521514287891135420595011912101869103470115242994360844657183253437293835336907661148521247285022020728668442891287872563577171354937245504778242210120803080701308755745415352288564743381225980350603799038559287338644913176723174218924293007019144619495149168391755419514216774439927778019250404610647421743974442004754537826005578929294242496508675038460811209792148969208188650627704763459775353270964986247485687638378085633818405373544736271292193144998742213727962430055165600987116296705284516806812840441157328372928559487732162849053762741939289869969947964413123424071396889757044206129024685574178410590008602704915031983149655491506671454898118226664990275747940098032500287395845926345154764451540739102481607568099692770518773479798506174128833358369031488318129663048430951570821211806944047028154455180762220160205361876003042818546281005256105926582930939126409215003391395866159407032776375932817920339102212)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [374784271350003903954623579,308312833789489383155113052,26861197685253102410981,153191099825522096445049869059996887612214553877782970555507334480086185037741241265233161,127328348633584936485983279317556111557094868581380747694761788249098681300924899667418393,23861218627866403617585875816355612912394905162129556193873065608409550063265301568798,475120244689819433395428645,127328348633584936485983279317154254407468888499593820640575610721260893563609740067675430,28272572868101419096840053354089376144209519406432250852209071262784199975,4169524714267747422169201941800,30830530399284500387288126004829485,28272734691963934441969877638770460635486492400355658668179550333857340718,28558900523671824005078462306884911,1043073832006327799693175024166127652105997115980478199768239076996623692881724184803449969968,275657519067782373536701748,15543241089980048176168797781663770779479482532616883207375603155622429022128150846777,1699015332611594980884369687412738942428481735185972072194849851178201459163963311749173812538,2069065677559281265163907729682279825317179,28272802098412620547854188474928054914792578513147658482145072546277399868,287131422228317885723299396899282099518,209388625539827987008608063100587642543566098917883262627821405267092538463652546466749777,1897340247535481102555741061525855279080122485499962656278627203464663202611207506,1897349297216123391295347501186100089170661329963238736485962190669188457240108373,189495696083436521322392773174714808939547852885989353930202846191366158583151211445427542,3451282953449089046941104512029942669535778582879115912779936492854617,15543011307810661192136630776068861274059432199873585386070995072390221375995367333214,127330231001710385402025570278209436137062237300872552901581432697414789284752867986414964,206050948077470339285865348755759603064,127328348633586746399972241377368372292588256719146092452616025592413004111659197491223952,1125519959678431445953234826497633251140116385191566740,374793864665728548914568642,18700085427920177788702376594237895331712424392448184510079888262925303446992496827844,28272734678792665879387839276954021184022382926774609989222458770924150222,459410260377588336681721295,28485213949601381162449,15543011307810661192136630776068861274059476850371954362427782742134191349423369559506,25475944474770040463735069931806163,206047540553361057245848460719685934548,70000334499586734455150847889561984104233344585927553861660477065139425548525140631022622886272605660,83084619905761176503669781140747984351,231611678281139963125412887042644949902687544065383009279226123418664772214240,15543241089980048176168797379904739786077970195183261323895079546028382414967000702443,231612340970125470067287530007071261812432518854656034494385517632142195989996,1125473186451626883978036085197965059662990455236402672,12549966909867353061870445698770288092956666695328361199032932805540146311284691962428180232543729,102811064545485761831606930409664169310570154545121308929642182705023557141253106276881682270685109746,692151124832875572561698693220074464236904637858111647150816256718517398020655828335275251012471672217077,1715311620422270869574517252920013967716881508617938910543514661779410694066806625378502909431,4697586921143613222800930177770236965799035778332062352693485110583854058394241350053773954657314478139579903]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 51130423861483363616325281849544813357169594173950004528019650710695739126945322712631131182527964746949837162779698549338817530679282128470959806091102616282486030059046748800833905213217467228364526393202998603754970130053382764671541588868664134366039605743147683864405778907959068332060661986202392631039230040449755901568778087865362700478743903876022633220390183221153738694537710975421123618429500636321344181670758419270634446507972705939816398332661514453201111825220149962456031609803233690987704473344551546789322237713279431926602301432975556277664675559003870793420614397164012724387146464459193216644107197037872023022893011492926388953220509726043109991746911317559536491050222141284445591161033089440153512958531289138526305755158720051685672812887352647535092724881289019524058633841021944023019345662825347167793678174397671111131935585098151799775979888121633674792647829441762486945932590742299737347617762411247122456545756261691937929005769261428371587835707991098819159467981428966554149967171971206135684548007498951172888382061342975556361123045233376449276063284132590874925199872079532356971954543279000206674542117808872168693132277232969168230056174169618839921793324081400511652706651033480030536208866674865588414932648453936272364691625266199112322750318078629329220991340062231859382326985686191049405224033707946467051852252089918058209473693957177438508382896001558954563114006656088326841096359923143143125260884798429288503516412050107834758496253459760373154688545746842887512164625213111900403476284957909072450353390401251145256667729370871193099784617516460665207290245085374257722431734350347487276433522913558154344420555153753468791139256596501009649434935284245619105341200787581880095579874874933047606971222299954085996900646045536348311460978251086624289054912867091986506888652741438380726126961655374045202114401395716879974034416309277312678872539661831551656407954306261301371467760118501038424608322130459449262140697177173369206415143189620814332941337657039007893297480831362113781905911855525040070578373041262625545830918755576701399839950364486032348430987103232094139947752934414914025578278016673353474908312579732365027014492109836722863907012971599455221176409365809521460772564714299295817870012796068745199770648174413209412308151950337670554177725477475953922621543307372662664860121598005761475180211161840173791496840622561832088592373222080364565914007177636683946033860387006623341875018818326379074224804959222482626660560285995205762508304526583639555519337844422124021470270739982478672597983058761392157924738475641159785573775512459593603189324123296992672891697533104812744797008897526208382220049876297084811164825283468431299109326699189025232979164721624180536624661937571014753178821906236775159767285696670346791262568475954229404487890561082882095761468420064390880214261415479702339968487561748339048197911395686704197914852417033265611766623732145349029687989574577278142935222540)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [127328348633584936485983279317556111557095234358247050138550077239352431492596620855549446,3451258266460693204192876137825868405698488329253924917356922435182089,207399332594188840439986534108000359183164274314693856469097872316754010682220947580329482,3451289531047576561219492842339997671453861953074147356361241417129485,3451289534462785783914270408079608055175086177425648814842820007206414,3451289532052378717525784994766664916663342273642344324168630754254351,3451289533257582250720027701423136485919214225533996569505725380730384,51428221709600960793562893315614840656212328213316518995205649,37340155633507915406866,309522645665370691153436179,372356974671531139325009428,308307963849053923833486869,421300394028652888210545635791620970027531717416653470349621370390,374784861591768865961188887,3451261558474904316888002570030840016867218293305594916003258842390040,3451251684442978912703342175784685017210605075592263956571464693358105,2812717047605735539791866273307,28272842528458589348406701563576957597896686133064722870714725256655707676,1267796893239991584389442706973,3070237586602492414321707228702,2931567749430542673512624135711,15416433952269241792575318232866337,10142205125085246017967721440157218,10385831804610435641393031767039523,10385831787685473950608843332296228,32209664899880449968965264942964265,1897340247535481102555741061525855279080019034343019930022837793994125050277666346,33507134947786305012361049418702379,10385831803404314033122381105372716,8276074915343749669611879468178989,236623354943004590835308113878462897710,71786750255154611560057517348058439215,1897340247535481102555741061531843417243588482711420210257297255076370714462461488,421300393955093102248982970590420312724316876602953992484808465969,4090226434055945436083524836915,3451256620956650816456534430924718230599826810408227582022076100156981,28272707718851020802488140779526533023736669103321020123178256030306836023,1238057313207405113260661677624,9817646992405739255553899744894522,27585344862694772468870785960681020,1897340247535481102555741061525855279080106146627572486409181516189290487223721534,1897340247535481102555741061531843417243583032211374457102443559561953722868375106,3120133661327183053025723443934136532257708518997959332930895863952184232359697988,278652987300160196255182871136633982236865847533380133729790333230543922208326,309522645611285702908026442,307100217071630416103644758,307094018911567440793738889,209388625658427130336452600607070534716492178342230374068793718520874922593914695893327554,307089591692840209402732247,28272788598688209843095887654888357473154194049318546692745518285931323097,2535609513289851920633771630300,231610684375726378462267094455024121869363221358528615037680991343121143865056,286550102550648480237821669,206047540632656924623975972156086722278,2060145019782139935793348878055,1267801731894731082500184088298,20771713123199060376969804688367339,3451292825472219278188497918458599795015322413831766037980386075516682,18174841629344269718895315515252499,3451241805188112453025935218195127089376948208932065001570586344726310,3451258266460962938376769062169520789500864651727075521056665825615656,309522350535431527503634252,3109852884902137712962876284756,231612340956637270416129179182329270347593858074789780897478122181816067465057,309522645665322302977318756,64474454409112587928980013229250322316,28272572868101017313274164791428797213185657611499529755654542038250987461,1125518498310500567640105921397037003819833443516948425,15543241089075864325619209403302708674391334962903798065510827835069129120176325697496,28272572868101017313274164791428797213185657354001955626077035285269356539,307092838319819180570550268,290169057346870848591142909,85080409486188720408187519901994622975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 345035250693871335566468594308394336991166218103044743507439176788456745150016543017587454053277413769933770639465309173521376483024745015576783614385862242117449388859592011000131514183913417304961257973844798796845276923843575181046655042461434876662843983378346160160598280255119929878733718133470341122813143465962560765201623682159009017648289900145365733144926900501581647326569217050886036964055789623672991824336911312382949076870143519455498453630682441717864848246245051239597564568415798032858291068870325663259587970034920318763273225372011706733035029206506769326579657139693741870787255227460762144236809260662745850281853106025056790597366553144685306837137521176666474512745533567080817739000636418861302584071726427210912194149357435399642874695391674419890552910476761861855832921322485285175250317313201036523353363060078273484204020993018296367476603900938892656590495188479606041174902093899087306940751860413896242151941649902852983831409057372589020814070057685432255385013889004312337544208166576256536763592669171801531426073970766990661185610027425720209580360719871388289283349097306199557240580122391142456709740431494255223279759472207225011541647479217891498058845368035871005459179887927071822668984029527097250574054109895910051909841344476094139587635190839531478205896857979514831491100268741504650680126353368483061121514830155121982149585131883958033471233310968859772564346218986709193639813980566322054921342689004726015253777895711759438126737087001075331648969779773794392826992050180465796132973186970658875889286007407388258588607553261797458356788411381626555516211716082898934311374137299680284494728296562954781181587196351316578130517994660449544272054287279663491095425688239125654764305238771910904161925137101082766236746367803031560617746162289420474552071667632599162581601815365058454747434141654726695714139788697515939906095030579016225594561881323923074809573075543094577822961709996259791243617285459546799198314195280170381267458921121029937473539645188865500720072358818539334023947871621211105165722718408546357122235354889986368736423194330535730407356000195147104551557410655214379019091112056680216129574440659603071600367056925662113150802115892059207189744085946335144081346405011748909302050656587061244015064770835281173009336728288768608439074996937516237937004027320272046508658592577488885323525266426343000264118001123218406167735952979565769441548759135575413425446601252532646833694516243939755648073292389092421439844308933515554873231709386341048724570601038021696839013953832931047508467208715999621866099234160162871349165476876001675265341225942781831117944661197464459874636228538598152662726916944612044962060759979341715648458547206160568627636694457478016912389966800606067055412024122295295693212073229708248182175181001547613957833520967310016958372078520373445786587298624359741968361980661672421998710271439406511259791620737967092252993066159371351041016483256014859127214891663288768461021847344918523674004983851676783044768902260866956259967598245070741033475015928121770379185273297947603915526048329842884023006028117564017222537975588112377253807442302186485026804382960949110852808295002926950510052248880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [22717259503954093552173531802116114,28272990841076555272043256625400132579094827231253141469197738915937558547,421300393562723348452914338061897082187022139188826907338873937945,2535602251470702813645273604182,421294165672377008426017482689834849777459497570194396321149788252,1285060426521840917223159052494453521686627,51427829309925112335709549459408073804392762510000246355828837,220049884069575509924946025,3367308141019678094922330579053,25477222166724803548076349318733935,379621155166037741365796979,1633476332651858685976300285975516305858676,210374344090879685070069879,275656339322847180016230520,15416473547005324375427447540621435,2535609513438434789498658201724,270826244305052601908142205,127328348633584936485983279317154254407464503994796166795764086961860117353815319934804095,229723357652880235920859264,2535592580064181918811824889985,307094019379952814336548995,25070019022813980751505098938032261,3451289536271081575068354648057078169470809402899111846086930907177094,309522645683363088960823433,231610021632827562413982849265881358617573714348364999827377165689456134365322,3109852876342722333381017641100,421294165672377008425214508844752310752180155292479385424252903565,34805575632566782554999779555319950,28041933645486076698768,696981374021653717515889109242017320411283,309522645340992756230627477,37783526007417282207895,15543085442792936682025162058668633069553818405840865509131402992167072017139335340185,3451292822056936462783049904235969392245716103297427940865599735767197,19554233678300153738670968645361822,3451292826476653656530224850757388788413645293696452846336958094287007,180782877922809766273437100696511193248,28272990798286003810480855121203605295532760604026915074572656294922985636,27451890065298370502821,309522350535479910310224038,4558181610442858664,38168702215699225592342113361329521248252206839908461038674096,5174099594354032917807671943572576848312836273,421299992073447495416526957864537078289102724377732499653874589876,229723357364614671102091447,1688005245907568336105672261064098286018744,231612340929657575283638416242592358894282811315037033751959103012764981829817,277149067753019218712570960580185465020,631633197729375572326157384552944462143679,25476925075622780022012931720257731,80423324376851669522807520057546285254,14006555826428095419675884380261923514299490503,421299791108076319235333797444784779028827508975262121514935165154,1897340247535481110783665877007820493490462489754061226778388901715411584336961849,10313855481637650319363157350124038222982058493166633048998584883639409568821759072467204790493505,46600589901945670597519278834901115204475921224343832197721239449877776535894831697483596029042711776939756167561,28272990826265808464119967127109219607179608482630897058987995587469549965,1897368296233119756549139442513791715822878246754113984154853161805750083840287215,2327189434230041746765912856674600628695695760588863851208158172008973109732221424,109622792952429546652018838112892792479129598730739,8544987155879689228099131117725235433353227289316956326604994690615261413868038175699930285253119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3190159471119684621707665404133860085888765111434633469842690000210686098337802776671069601916388995552539935344438883737566991580868451712972315596361841992296832167455941179268861499380296736432104696517429767482503343606975429069747474556820289994233870039841438806623567683048522519099117033323715146239770251732131429905966917304113357925171818996086594995597354155743980131619193655678805937527527190964105141647662028374909856288759997017654525988624153860045601646027941378009601555914586628880046832379668220334473456164799445302592157982891589439603317404680354960103869929606378714048207100614060118041433203348195901665590677497458213018492190420166096960782834611638542807139833406471314384776477128492109959368962663893686486235900041171421597411144587700436957558703352721047597807177678748803053284484201877032757125379104728225898018878596520761866087380869511927927902589721296055992689003061594009751535519715384454564445346594908083764350952507324641548137073523333380691152097394382386518353035059025036673379766819759867006201144072140422149571435497330107270854191107281037617449795430969193259233545469063317636907391549411102578386374721083498545764419772093944423868859496504533819469364937364056517703734571573466875550841990889705034787243601810005771088222091120209886232272726896443351883740202017422737262668327686562450958122898613889803835497055946307151045682876121150805253343345693654532331337716811521983645317520829300457881323852225551366971175949591101550169492032693298070603162566584165822647602838443856883584094688400602411650016666260738214965771333145242290514923515624580991124146132744699085457745844182403245435985181797977532132642771481894295294792135171017400896244298198231153298309081833832371438781927299254262843729786603889496025300508475508197793380458781064494880636641128765434067583515730093648932356110943624323620335516022860392453445511465669247478270244359590141526858110278647302223965617805849307316319315992046973055378751262934599215258837889452427471951271374192678217153496043197888978845398159896020492436683976670598067957216951712301918115223504250995906731464959437289815643841704143145516757753186675471990110464564681990599900084258369942884933427621666054937873084795243880616793495017137175146068491573151155654377541584270723718932447667433433222615378293232307541302156473612792534493237643491821087364296500000544804878277663921681675863328335430055395414701492870992221041823371657554592135481959812631666449017585290263079622821486416962463879335608276838435207956235511835459265284961745367949008170137261266189888858994384317784352438082049682233257502565628198477120335425247340006770760166701934901511360296973286830657073720910265228143270071658503599811725134766800588989645352737724145414414604565187325772141469674273276834485026279936987940778111130892158671773714706949541894749438556516214205730675796152980660646008907169874092775419965753234302972038374798787462977639371739614055082037143614597021646385454210814227001674057404806550319151943589724002)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3723878398533872699523302990372,18760793830802231822168609778826130299006724250954111442971695146901815545501965296170,1897365580478335363222711241002563091983591763491767699048316457113312363532952375,28272950358366003084506196612851660886427543794778439743224656924655919948,1393961418733795740560005169843803675140941,5211438136098814771196556147455180571294818754784448528014389390829081538500582090122312456725288419179307857,1393956762541538324597907714229881954673492,15543137321269626347179461410401290642521995528855259514691898550032308198168163427167,15543233660287871794249116905956257484868919806134662450949593012882166477652310795111,127328591696932493540086860813948684378768393190047881402883834032403113377745849235186587,573444381059123070690680268612149244686675705036393090221637265113167423276442833090434305459153793721265,84503786371369284442329521079113724933347389449551428116360755934905198848311150812220738968795869125368180998142403115877621517971132689444421210383359]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9905055007253835125953689369184563900706962478530906591633437610344734156852570800971324963097859416150336331513323406457709634561427601549571047262753638344514327605009142492418085032837518778353435400560113262092489207029585190854836459543477589364105411915134930197122245855842988565350259627105333235353555659729547301768166272547743261595804827108119026567766686463153245271794130881876774759936466031538197832957755721275329175543220649759996296055937586359346569154936814155514332480048589642223735480928813636313940593868835811881021599853338816579194172375075244291896124103277848092835676539163560865336024151051680188317488020198130892069470763963615647034308947694895070685789036788941195701447417753125095345800825903209711571494494210573687132235166036131559044915851333795163972973834235037151636314932900817185043351305087185516130024751884623884052732707130286584047458723200906332054084406237047720233307009510261805535945796976237071488330970982543012066699069332964071617109157196212330136112254838860563779039657402489792979731742693605222698136851569280278387151435111965666535565697651749673808258973027713680022184451943905534509536602074249790961119377211579356956812928026429410242482310532744408098403774415885115057494119117232835685325297997405313562332063343662374692267941958756806766449364085549504956387893444232863768701389086592799090149367607484846630209189090288841673448376865817013071646991380643904937740122668980716792656001545564085079367430018034701374264145770022020828577762813623996042872311974694841670051494552275903055987668474335418594230709131440167840377069965960858153752878271803982050360131365456288908317257158636266567882152677799071962720749901234098237329193740898717259440147618908869340651610652016769927609971616781393175205485716691372575821609274089107873809655100126079905419102549716017563366733696897206937406930296262296449305140786956826580442717913672221335957288053624054129858881699955563155750911196723077162093867984926252670746164493474829778099410882228150911941013661572044954795017566084286010164027297241008899357220966613958847696025719621992900422422383003004065529252463360434629609117329434108162084987782740830167096133575982333457137509469825165492133126626820957912140184995087397781129079843367665287191618356063432490163537686982309754234100358922164595764898245608019245999228473969366019478302825865309446944226772509556332395451837269856677762650988519209762910779591060590603241754088805933398382053078862755466022638531304501449853333001880333615967155282427764069471923021759495149830053469445388190444040306931497950333569501015078593775689489547252462266187853394045084685979964855061989330400205558663565997339517387331229785563195861986644442266627398789276289728620184388356396249624675374237634)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [231612340970117243749900688436062416249738216720326086980566785376820864656460,5761841959270519550889868530670931678856876087752463884912442155429367759198530172538328383182082149391213732,421300394028616965960419006103231575191827309328459975511591789855,231612119831126724230932336673544656956150768990882890638696204266403085067582,3451241805188112453025934995138672449148719057381494423919911194502605,28272640323922072022064823634829854928212444662475587189494398366274987470,167502525319324692124102191981284435409,379619974628471217819821523,1350402616338675437877422097699664854394327,3723878398533656460770491016664,1531978382552167121810357140963169933222261326905365452109791209348091328468231012712131536351,1897355630921287168230757429727508489768003223846855237713132977069079334864463328,287133693977018812929364451867711907298,22717170333585490824870647099401700,309522645665370679878854117,421300393979562135568436107532043591959237585054380564702462649831,2535609512110034963041860691432,1238086328017407707915699922410,9817617254039059761327089031882222,8118407789766619059286464652131184007200417268,421299992220599992047646032706385254579531420047606439119021843958,421300394028679827339475737659661165165727475536803052665596454392,3451291179967711026784837500301412711418144346630813598976093998458361,309522350283232149005575674,3451269787604751599754316385591407723852479115039179612834517601920507,28272963866321753176364197765541740731691731007165324270974141688720565756,2270554701344528427914756814278796985968127]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18161204554907309240228212690106919380930765230629608098034148658959314665792579496866594991962181873318893472574984455078813743703471668492237178852257368933262214978381950892757218194977181585030046851182885846947884561657785427359238664959051737386283008479835146173591359079551220007670698341598669325859160585431675184333273742819067442175958398068114454808134384606643214665331513080387385256657014694829355977065879116200489328959766610578814838159883389314902886841358428666124835854305060714286706779454392722819351461855502793817362032823534764955366823332732530594087295732883363346256691567474633202246286104883319778462661028319487093409456862230772627704128067990501092187969668059836270112406936941904473707831513583243365533060401535792418096028226319461298324839000033761513308151920547386697466334706944285714920396557057364130643007109513780769906010715073544318444737621505363189904008191739856523972849607904242022547568298805214856423129418745957040869738230780296402958013928896772465974935130457502974898579923664063438032779558425307370547744523112173754198187519578112814550930129048051715755242458932827188768170660974835932141022588613832982869335439901699948502501220041011590672763919910498456183702059399606042668457700516668033908477509906696851352586566175248162142687292173695585867920454131656290357942349476567512194338404843799218573725334127871159059237860548828645521811815021983583975785208656394188352697466074556776331904743086138131379674421923407227474057143324701505486577729307540139034267217148138258276197401645749078860207303278762078920093153940811136020971497677803878529141804355510842367346417719505029291717432074601706682815392561849643270846760149304771146247103517824595259494364204558166201801544509966806264167778753773812184051616039030627078017350682226320816256428898055441390501880109091360372232857700656129779981799881939482611795212950056051750298700487422340528900685985582617973210128871573110240103230697353508094643491876273551126778033920167945558904987136063570488185679347209866966904778859194088114261573385810781676815183929637901035565966813348513752202426108620777642301648727232651436158190175359547600889461574466190172151564613155003666214126867021662710235451372778300995476820017927413711183658218413843262242532658025494229158288986773846215297780291696808717988157225181048997160646032218096235601355358913695260340749595836601177550853245137425876799894051788130380544426132026870323710580901549652484406715393930169060169306194693244342846510765477843951554865245315885677042096709660774202596429261839535903330168457834316894867575927592411143537854451840039731462838217880578872298786787449096688486457651860599717722586104311758097926389774864088607620462706176236240171044406974495047886234357447781223418201114933814940133566700973560114713873339883904806347385471164)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4192877697313369798442044583406053809145456129,309522645737428285191497218,2535592580064181927608186349059,1897340247535481102555741061525856740983211351572279039417782932191946246023489060,20284727257128865654763462301918759,3451292827882945163527572499196832144086622868981578919960423080830505,249904681042742823795219638687345452746,3451241805188112467992443047514455255679427808809268616540502006605531,22717259503954093588206726867986140,309522645665328900048004831,28272990839433260254571817714377123128396707502253553664711617586446378723,25232407009137734354623906280154854,3070159005391055660314035693287,33832327020622881016240913838122728,231612340619558943215336559523320403028878602889859991602377507458729307449091,2282725275386596403132646593050778263702003853909450472944439676690658949864531966,25152030171259626384418494313965567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 23474147977739212726715584852448257160688827371021297516774431825657835167688691292771292565519648604260863473889539631719744280694893912054270031519622851383113117785344038712133443334618718022431233822204056838410180432454489162565131489708317317215218488387720321066967143676061836159838340774780614845918885847109770985938620982140557767264483604013537178727370700642157213272444435896074758486010647323476807104376252045687620827200421833981083979902398995372953372948923003273070881712072696159408362262276169108646240238285584025980309393217329557013278006295662684720649225105085351933139983099727831291146852395539338778355756053495185880703632072570202885672176574806596125148507178748882921956227618368995641438297658570147723189302796266672416613363490372261571625226870698727700107997442720511591315236529317222390629538423122599634461285300296642113796239254495352037247400187158997251337138458313402505925901585129741433406288059872489327977036696808084707124636954485088274026662552241218293744782533314416085516860717530714125867726940809007944534108239079285436973177576828212685795158428569589905627896974146700851039265139614459081637719355602685127762381600296182885930646230782802969740112569124748798703127470830835905997592321666469085522535810643440498251010235602462835810541297287373383753043187310804941213492272261319885211281965595989795212791974523135291274726668240606830717716718274476446377629179721216520651453581502326663842812180165871707708713793771101200326999383364459854189368211850134806277983078149769552541794124938661354261594270076968043719217053644449894413655396269219015348057713469426563153016314491957816698150518784283807073501989989462944699501362675615942176397084407129141356903979450069600179319626584825056890528100376778715960515305382908255084007624914860869206194783497903953038747518897547865780637703060316401803144111926917222759224244309036538081002463396379744517998602413889136573014901044146047471770484273769650896212193498442207081045177705111724296537310854242546551637400173474941467058235109815038804544332646957562720483076113774372523200581457524942700531149962787720780327337074760834760266954508853198032639459036891605847268384668989916306527750765168842028918981619701914071414447101762596630310695996080733484211930152375113002169313720731274597232980614127668217766400919886844887341091901492307676451221666127634929764062159774000468817809353763863207546164319333097815251964208943718675645466651574944432757932297200180912042827805302611533780767968561925795319028640852197568910845142013772439292793950264295195079252781401878443917783513615009226232181358673058422613967013482427059042205778720862561934270653612805847665374007780059443492806607220094770799433422078538803146144819366285670116869399192233694436037126348540980942344186462731962834124468032722551587547083849207053)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535592580064181927607917914123,9492781785312724356031474748303398,421294165672377008426017477245316735356417182949337808313823176744,528176726389724575761953505603520090122284,15543218835278523295512222561477514885410452077320552036892371017288273851131994712110,20609146729635817703698870047778864,421300394028643904358598300195520260968683704307234572807753869366,64472426158248702742460201314458150977,1238086333625290016693999675459,34156647478486546852604745595627588,20446511119033923210399077591066694,1157175701578765761426513241963989854373997523979434508534247705247361937401036417337272084559,3050435389646198234879079262289,3451289532052378717525784994766661592619500038721995066519779971868803,51427510458053834036379083918367608703975231597243416189315229,421294165672377008426017455461263726702724494309264456043836909727,421294165672377008426017455461263726435323399865295800909396093088,3050387023758976494331505846563,3050430545678778431340501313884,3050406370851734953498916989306,3050406367162404157555710798203,372367009952535209028397440,2941491830782053207821417982337,51427510458053834036379083918367608703975232065644168936860034,309522645521213711971756421,14006163906221406415744831407741797041041549702,2535609513881156653866368346503,290177175950145438522714504,231610132060727970636806231992760626104154395133069638515805234618890615433609,231610242488669518883945179357903467794732128614290287058125389900539539401098,34535439787401395218827,34535655960183509002636,1897351106467180698697278909299945939103713791425895829423810697928947057669613965,28272802100058125105112529119788803346684701491741682420581332909999171982,3451269784992594452635171624105242272057011239307228080286167162857871,28272748158765999454707736610372361717031281240130588972622625930491111824,28272748158765999454707736610372361711048538314522248444330057324152400273,28272802100057120302956222827636376679439492011421114223613525520662047122,28272802100059330308645723362495459818253957363693574072826670004625648019,231612340619558943215459165154727525338649241250683535641802903818240980330900,3451289531047576561219492842339994347410019718153798098712390634744213,28272572868101017337794093445372238267248470467051413107007637000100424086,28272572868101017337794093445193815968783543287410591436585775732477569431,28272572868101017215188462038339153258134171067705009956484360688177686936,3451289534462785783914270408079604731131243942505299557193969224821145,3451289533257582250720027701423133161875371990613647311856874598345114,28272640318979330852148557942178192832434562751872522385811847561859738011,166172485690399667443894345171471870365,42959920504229657125446946421807328735010222532865113830613614601043061154,44285055802813445372634419547364517621880835455521828049204819252012525987,45168479335202637537426068297735976879794577403959637528265622352658835876,256304671069313787247896997,231610242488669518884067784988945259280326221378680468890336734874229309090214,37192905966481294404007,33647816052534278269353,11151712112846314364934975364545932863573764523,35422018535405177448878,28272802078659333805045143646222820420297502989114722910874393245656197551,28272990826265808292465499311594087402375343361842461947560136870118468017,231612119763675846319177013202448961871151147440248577340891140269142195481010,1897351107019738326753688516229942729030170167755383728489331282745710524029118899,5351970707595074376249828512228855956167476132971548255575490442209716,1897340247535481102555741061615652497930128269055024896214683751488760768034023861,34978161645170424457654,127328348633584936485983279323180394700025423772704500963587304509800823825739068993579447,5761841959270519550889868530670958818180052121112844696977273725195373651672145580758948569557980434739734968,20284727257128865654763457466509753,189001529921146844196833956672386157223302268398946278525293186754316692094825186787764676,153688423284280738371685099914146203276843669961214106912108758931427709543711588825868763,3763492480381300654498920671708,27260667799517253056828850416560605,3109777922941762106782305298910,1897340247535481102555741061615651766956231360256164360230345305414765574921267679,45058051393653988516827112203939544472555359660464155350056605256170514912,43291204328875604187243814703196625956727875763588536391934999054877895137,43843344036618849290238595172178787992923964481362167316348000992781838818,42959920504229657125446946421807328735010222532924357837287197892135528931,45058051393653988516827112203939544472555359660468991643702931725612919268,43732916095070200269639639078382355585684746737812277425111727074643454437,44726767569008041455030243922550247250837706429804813089055130562870553062,43401632270424253207842770796993058363967093507148098870463925911901088231,358260048650815080608887923330108256957929445276187900527708168428052376627688,25317301342064067436521793714355596404681794249667248160792896516830646690184373905898,43401632270424253207842770796993058363967418114840696042145262845190646251,1897340247535481102555741061615651766956231362914944909967916735081331648274508268,1897340247535481102555741061615651766956231349621204410653368485918922652873009645,231608916935483533026823860060504366083524335968799789781659327531665226115567,1897340247535481102555741061615651766956231362914944682177278100014444033438296560,1897340247535481102555741061615651766956231362915918604318076133044495232571189745,43732916095070200269639639078382355585684909086228040955598605190307949042,231608916935483533026823860060504366105308389788977614942746235034913884383735,15543011307810661192136630776755419276367350408423442171984539001380329946902764104184,15543011307810661192136630776755419274905447303227804171020239406656068741095974119930,5284570840927197776763160974511306879483383271922871480597112180091387,15543011307810661192136630776755419274905447303197893863490341961705942704764532075004,1531978382552167121810357140963175557554459083834569984769765754069645111226066599172267715070,1897340247535481102555741061615651766956231360253649153258098383961269865965464063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 642839888984797140890494265367993440149171184456737832672782327571575038332910329711899354638514883627112643288327521226443148210763984615882258156231611992611680582716747562636807931813953035788823034146183721168461011185215203673193794609941592195135754780609567105189884921457625736030997104757449946450574238359064361740129879804613597922567995334537247533412786115111495041180153605631005488207589110454225422290367117935627932617374956627444106069025912493567023281306849175430647839331000011256680661733711318456187535360540021244399363123138248005004913494670406413751126750321429379956377908851920452647318753038293761683423490005000434669445170647499573594535690974702318405882481877917097649110081295936651678761120099689956421016350995086890728886711326882165837060501724051220540921008126205096185918977809848044831607167786236515180870154734236484347012999940655048800176392518434951179752440991346684013654543049495226279821160587527041005006114343799455129328699060707895791037607954711212955418801553058043375383661200286016478967722317846703266395964055124106913633749740514173134027686704414077721021647620493752514946917672823154459509798126755969115942971249500970479289666071695600388155612513624166715989449886396575863123254568304537915641471497336107374715767641842446425954205367915853243961903628253609874020999709909535152444061270072572712888725860852590946869963439461692138554490310526637818686156195654398157241255768538411235215490726114804354289576567773768667986035994061890473113353692595965013750207544613060851153418415601052117101137764615205907686570134303764677979942468116009745732549079165162154489436766304230502987855209895959558908938849404581022221806639245111540820988825845459894606131832201218902469463279998937788022993240291144008764515339042412052285472236881049326960348986791795312293255105859486644490716093344989913861975593846984259014493971861622957651365244443104298739066369054052114723547843636858933517718577039550545021625978704161423292178206729528561290611395930911894240313375372942998998039042358687701492233600843876819152299498332750106720687775247143125204497695494668439175441763748550204102593051011615605119684318228152072324175511406331512043410380558432382763229638353640780120089364723265240036056406493543181230945343759706880803708339319160762541383086961200741174149992923013855689325116047333235766765968042103396477642964885566305779008705404024830985814309017951616971505005229591390038396067604195780442705079423827226016655634250543239824802561694233781935152738609531448482064966803431441037206389712424629790783216544967504348689123862274851675638413877043864964015144097253578552587872991387932610650478269381205689257583286146826225910628077513435175930329770986183626455731865154648751189331375661720981324774717468398136698654451646055104424726331833062342422610323118897723059524823194313367599986852764673371098828266481304650420421429207068055179414221909254054625930821661921512241680371784052955137858750776946893133916616065573121758415404875456603607528615875641047065200976326887357662799504063217418352645830974713629637426287564328478814939890875320933232033855224718198152631911370947727224716803988879089978885429368445616844387778056330092)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [231608916935483533026823860060504455313736360968630968776206062246551129729536,23861218627866403617585875816355612922625505831872518004870647725203646762125651520001,380875691079978400027554131339617613960523898342383849316846591536332545108483,231608916935483533026823860060504455313736361049849748545047848239166269467141,231608916935483533026823860060504366083524336212158955777139282281437319014919,34015257238789086456931502824296303748633585304995163639039237603501976073,15543011307810661192136630776755419274905447237877636795522584624770114111095886195210,2290135965674100564229566623391872570072372525137497009796937829961261289040685580,187009079901387588111615861933981391303034556310582840521726426047369457202805950450018830,703349848543764593614485904622919777609869643690532799923983519807871544159308366374814013660329314855439,231608916935483533026823860060504366105308389789136124467447054773261293234705,1897340247535481102555741061615652497930128269055024866499284449084098626609654291,421299991975370775783831123793045996859021512501388941926316550677,421299992220579041788433074975321610967606113653291372983780026904,3109777922941762106782305397273,34805288373654612761776108930771482,3109834742898240070094595467804,9817686570217893417520142572562974,231612341010562097852935166371094743553680531922202346346001886945505163782709,28272963838339336659841060454411596512603023527148325029684674792147298948,170161873994436414613859260551993436814,231608916935483533026823860060504366083524332479888579576374791867280994904792,3451241809004712925743969576267187019948183821301415993949841141967597,274490611761449387114373332245171972849,1897340247535481102555741061615651766956231364910085215589147214893576124751588083,19473331791831176513927849052121845,15543011307810661192136630776755419276367439660406890973155254363535815946331740875513,158196793197129258601459497002615646970,2535609512109260299916360067837,15543241092695361060119090481298392659345797891381754667097810798675810856256735718231,231612340943157294671386597277797469716660683720566240941504896907694534732667,28272896438472668783226607278821486847164249409172481134225894709343988607,1897340247535481102555741061624642194501328871510342802370489897403257983192705925,421294165672377008426017455461263726702724494309264456043836910470,8544860831795837335086489798373325155390326993421462957474542906608154614231280630141964268383121,24339961233939865276169993921375222,51428246235517753123515482278069415715611845888252239663770615,231612230582595866636167756520180814869600791807235708699280656806244334349311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 221488941805963640823604847886561665541363704204195697737869486303904461497246574406692915213612842275558682470146571350658722349182340520547821366139992493405282862005769579588575127214751906206132815181032647570394468719533915392268600034332787386547982671733437325307743078484016017690797538769370517872220533283261862188700631999495019788113182902441781254224746943336999840457590953670427667796170992785348354520335949275344905813945751958534845135078898801079959821969794580459509838699980364532352074470270626868764413971039521676493679869253861946436126266568977241025369066305080030430283542107703016658915956735478043881854324987255185727295310068982240306833721591138199495348390301377608998457904445655508105578049648113278291380631951914506379893437294891753384126702857328536840980365081436298060760953425438849866789319882578027172464766192935625801107531755802335742433407303904882982438812116878807533161492007980020223822908046361774565057622404069331001386643467268453010887325420642035685637662916607080196379265428155817047473102140166512547952536430783535033731270044828092918633988639254221145950021540552905326507440173386116173306736463496483994839293586723974743037381670777593480823642657742448153019464079353808039204361172962579610481602882387102046824795782661729621894312093688461151003602740891121438648435732090768794149060834285429636862817008312503069435282401761288055872088834630227681007100342696227768331378295233021680970521915942057057989096854371033672345703642068942894243279198319480167966520179297882526142720299519632556620318291330805404138319573451902051514905398240494244109622161060183178066113796772827241209614192390439906729162631040426046951325717151859776697023265252625063452148674713385878272435170916291231006661600695243615605574603983167904424051340230867259419183839910031261702444726032785259364099618225785429013668286316133637842622128887630967843631550612520927676510841041996609351584847493532002978233500804342859970187327146087904706510029113877177198684816947042913490815407712000824214863145795976403082163314630466862268284328391404908748554642233624538681908140401265978100910758407526894667938629927231792632021946063203681688311046976833619573996301322016147516432090866356865702562169923858317132201237872910622540484923649951427559046736052329462794683741173246693111947130014320290765312321664106928676922727732771890543906160748994347500582754235894585949932259483730312895308989374724871740173969505942156724251967700329097892487549049848331620229707553842496699777812196408206893993296921637475232306588637843224038744403129014712948977623174122677282967402676734090627769087218821215214170339604528210829222080847529517403621381990002126853290115603714956913812480148787401867879257032392123459118413437789348921460215672831900741958787744405897539474542540840717416452263649527922164242881802438412221104568035010789551927361611310178170273362884636754301384577787638816529077294638806)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3451291182377872863941710343001266588769737330676782566459928136821767,309522350427393520863947784,3451291176551839628313719638655606878975077207160689780250307004902410,421294165672377008426017455461263726702724494309264456043836910603,208709404108663928417818742109026298894,10616428886552806591494512167110823611964238864,3070215825937757376390993587218,64474454409112588224182001187087494163,51427657670423073676114120833377606468158191953999233180150804,51427657670423073676114120833377467818873791991408444478237717,51427657670423073676114120833377764924483220482674420268051478,51427657670423073676114120833377566854076934821830436408175639,421295371636105819554726877867029757835343981520570197156729465881,32322316867520503622687,37783489987423336541216,51428221664703630896170969241948859142811042757156778382634017,51428270755449695356274205237526843894511928653248456876272674,379611415068972046080715811,421299992073411566224535154348899924705840967341591913806154345508,10385792173607021534202577307348006,33831673308485212695278006945754151,30505942491965964551548546917379112,33507134947786305012396238086384681,838154024171160785670010184902328144271888333297822763,85858135808565013868955798904165011915267290489566992178220644507796819355384322067075904789579279404,1897340247535481102555741061615652497930128269055024866454553603408477401411005497,3050356800170584100454366063675,421296375972320620776235094152163465522668961954268920884524658028,128285918066809520946887028202214567279,28272572868101017215188459480309825510166567157365987270182421958920940912,421294166285390192741480893551885181817660812297753513814750309748,1897349297215894213647523939390163402983862864569198343499865524855352424460627320,1911592214182306465482249874809,1802636564730466354233989180794,7870416797987819178001300456385915,1897362866601243863624381001057601950994555923004694501153333447451898548625255910,231611678051909651321212965784199550488863249306036994904903383464226679860720,3451241810410955368939132154813289264534166783728531688558015307230705,1043089251940926636343044505075428842026472877101939527954796565274850917705769729690923085311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3311910682131086902093749214400402974651838941301707570714099212901638033804402846478129669031890567177132128781615988789214068449271114954055964366782941520355938629886276727097088618371474954467686254135372469594783923742114280423844049849756555199923761987078850590691415468525182244701705143880614665844955339028927214637799430809973925048705823922228347669180968609032142628231437456191633077157078055425116627201848955773890488330107709056714986594733850738664543521390312757310996854685487093903787617300840033621458257625727822761682763477655673331851465761645862317369950786369533837011776759259008148525243752295461883359244939110219352031098552759401456496778235225926657371694525569311153211508270023674160959502250675029456391746778239985289381201285529987327571083679616885211772884533188434323089257724357113328271608355019974844275315926014020019749467725465916203985082037477390956194846841749052803610477700782311741191637193193207619128735189760388865976897296536373727386113165956815241052950802685350451377706760308137842237230724327812379301998663939251690346229131297043415636797161343908675253343633948517300346336654339275657012048986097028838294390057058168928160276162531036119667140211994338256378400827754463553252447354524055713624802582322981806719153296797001962318273345318586265843139401955836429494984812059186812126398848770912374024615630724481975969670371863705631847074036468141525697735639738731905325354936355208462313749131614531855914148915857855427878120007332778964261461986779696426658650959920142026945733155004475997631577599222068331707341200533350357639558530506542251072093091737407066410108788398340569080498378622581105131998213234593654831200813235177215126899408443655559551317913914168037711003705636517008671245188979884589482619956845334431791499212004352250358705362733552901376224288359743880194033523400935614177964519028281833588487583691218596715165489323848656394797505171388432476819317486311947884688885438651939549443959908288891992814888997421137506217743413739411663192042451485237568622877911939798791525446724493865838602349111865838758185359327417188418742817197580595840576345713484705567062315623925476167099468299436076759265802021411744143858610891024914214029492414855459982491680639145152819576562591867360843679576101326067192557623891465986964578614565116638471612837344361902222937326474808032718329958131977844768493573062302798828310463206469457551015752585966372996764895988121431534490175291967988109629465803918488573218324755476599119121442681670984996777683820892912977533992920155817697799818584094257927390847638719878810756891154546143488803278657910881079498523977581474196334570951263938262088029666626341417412044549782218779262897819093083141251552877732970034229012452449688878905151735019594603255650931124486811571930582608755728718384405174291990914586797502598071779889359468052394538554992355702170442379574802098806882316471657033644421718645889197406267928161137752167923296078146764127585701937019538627782154)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3451241805188112453025934995155006002193076061893333657972865397337716,12683466099612409942020134555405931174648797859395267555692673974862336746470819498705163253624437,15543011307810661192136630776755419274905447303218499412790464537193520415597893135991,114839207911939921866891453413473495006196785448875114176973582485784476236258285080344565447139667579,309522645683327904588476028,167502200800732343052534278608712019595,33059303885329165889167,19311171596153290128352622249684626,3451251684442978873792322583486726388786870338998210028562863325359768,270826244305052593585827488,3451291182377750171508797976361730426993492829024470528144542981336744,28272963866321753176355210991750752889225613690394183267184671810424581805,1295948129870932411318430232417375739129519,23041778044314926414897535674625712,3451258266461306250303728033265148258323214039341214659207535862394545,44215242056519685328851458433137442761523709423286,304682366927719370751422136,309522350283216752083873465,28272802100057120621715295327741259217975673658685424416311262934851301066,28272909946427615406041519541169793112212171248654465294045796807394373324,309522645683363088961089253,5174301065441922004403806398920305781714235124,309522645683385090199990028,3451241805188112453025934995138672449067589418966887742215322874949471,204718312339696273065249588471487442790,187009079901387588111615861933981391303034556132127872955408244830681593141461365293756263,3451289531047282307107677483686424323733962630245225590142234729918319,2525695108216388159634749992816,28272707718852025555637515568982534815926265163522763480297070999053971313,231612119898526596925635837603061588227336766273532823290369435583811203018610,3451289531047895320291992947222532883591666982463990796449804823998324,3109815400085126236027799711605,3451289531047772720648723676113864215829494957729301297320030135824246,231612340619558943215459165154727391496058448873658123292897753791251176402807,2773112635984218767575747276665,1043073832006327799693175024215493793382608275564143427426091663394406183716484222873682620282,32174923050122514116478,6277772283673937836799850063474059450952296947060931735423,5263476818994392836648084941240071403140951974,10142403194282605805147282453016487,3451241808803845670213422758139428373426519238735844045698546501857246,170161873905243075830731841512727293922,270822702602318422119231459,5263574805029619586935805599109574319678205925,127330231001710384076472384292954818528594780284654597007424084536869059952882788865060860,11419353720342388965775110062583713830779924479]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 134839099806056590396686011312896053323924232927517180069752081484243815275011116588737089622401343842639199049863743507560802196383579713838332357995952499038869606295263979669088008371058700169586535146121643139623334057615150202715218410294235312237460503609694931604645322615572062676945982121992365028793619710877155954147863581044993924558417855082188196797205388088135375141132146560609028725504303122198218978019927538681200196593532059755351165676712987868509917829671841810696753637547922796165709209209965995967196611821179749945145261526846267851570123395694061079215276396464018174589988693541037991311023474349028123274502315529746363216603220119986143927255072299532840519102239055943790875843011879848281943298225647406467676106639006139381996676972623707606235397924106340205056603171139892597169139868194956789657259136307460373633799654883869915584114088040689368203676673948345892210993873345288062618443174752427618632648381546106375201087905537255869142863169277798822982634566596077552085126027651148790480752944982516844373759074080330019264571470068703273321022787928816507789639578345576800145632028390000013868217624800264907254452656553334030645949926565102569821171544926491993815968730725222171552763763991052978075586671752026173971944677410669891278107721487142888568139050999901246930198647619536304477489056551441065250827270099171800522414260409811340423997439018609089524098730077994362197819838051983861957884425338933864650013247933008530474488622212867377268554056768953507634389309209654638234656102978772694690693426621253843011929748248701791087140781920055553637919462966826450524449101281487264469802601513824235332591055336468471476426973976553309403895450921179667381112252093327935388121388079616879668818005684094043087741944939008094737860494463302884515626032224236301934976208841588640671984608940587009218978548290987212055380911762836264638006292474699400406060880309578126370758956367786925229652148538842925242605268265435428220632571535244868820855360426090165568964284788107041319050900711916119677780448928315468175411620566123223186134690689436342695699864583469196628307033338461237665537470124159476423496605359243596718910165130639684974441307240664853730534219740158574118757854795919490134430075046042446874765850697524212177188261180405242708002078158806377653832502607816982319591822922150355976774433217256194621592406326911749720583679493793164591762265175982500384434866127862380396961470648138369735925010370357560757717174594925972170402917599786806711419908527884575332842844170910587439765771856586078352092764547291458728432321428715838954126302761177084550671211415820353847137748420214301774321546126662000271776620480036664977695235904253526560163400294507458903045736638835736163161338261078897296264686406733669644182095317575540026976603428120903173155183374072132659378395413012693263976876539794025222089993476732020961962326206492812335909095383472719340660343403784927121552470826557385835574029976190431450474059616655259091485352584467116583675691700311442180)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15543241089075974618710007848261086246166355015216625611257822819442023920028831625233,15543241082742821823884295541512647073254771313480387534660612358559216345028370542796,1897368296122691862721126994085220165377353735731211901343310577123092159387316436,7870416797987228882221728076181722,372367600176287973696123099,33507709397909322960942432741175516,421297380308598282645157405894415414559079312427914235630320529782,421297380308598282645157405894415658245106211634668998547089568140,85080734143406167983456963770077589901,38482632058008479521185220017993616500904379879768647169204077689220498034446972910294750171275107332339968946576,15416493386689754228425211498803629,69999499934071499449028524428274306641134360432242576505341899626770186283484233064963078182711243193,41634785251729438127013623215723685206097327413766225859289737374729155020,15543011307810661192136630776755419276367439660406891541151863409615790679792083186125,127330048817200806164680664730106743243871798320800099476129644846001431967854395835462143]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 21987364814705878252586062899785399414725214235896429197342701223093648637425626896779172412609191274154653741650781037687960314962219168592431807400245237099812765277704385451683167114694819572577752376867579102991518257816845515539352619746370188461718402445326291379886335862864096534490447731555398942580290994402960069704672822208537158377026236321115589265235812379423742917899274211260275202342307673992815397070765021441288414201245340895224889436955009419655110960842084118799933906597412711171298983192597590851992857504370158355586146732028101789687275712505087993771014728356723405672242107695589924721533957504540438804214215915867302290937561049415093153917556410580643812810164589508787010038554538300221602064984116389744140773702682752749936286723551038728426542740303892023319113339952088852378667422305941484353053628801182805889562854803242672737916080984271447641525452917570027370642450912244685440260970000315130476793776306400777547980591654015769740762721833181730380921314556386336223145789890781436251734278420084817125842853742527339436371331448384689914791352250057482624386334481118312645194779958416213528384280835212493415409963015663753232014294043398585232555766303665021198673312507754456312542503092196205516689050975156467597095909958287405112615717716702745033645670900866198192931954011257580361046418135673334947216769441885890356419630025349287309691249828041922920800132713815529687441181384835632083758716462148150620304103859465621930722165898954119229591304336254979713297857454505243048490582521570606549310778574127238677207670057106145881915178190574033782108559594710620605017544373195373638560717642597080290200477421290483352846563186488125465491143645331614025976575459217303599730211170322724588020887158509822731408682301918171241052567033232570660794462456239417239993891010456123158443154641818524937305722562707018610891856428050873399966132971584146688320007986281799910021592555769867345784646355804014418647840095580346870337428802075960456399550028811505684645514812982458146536665383285218813347761197933138707584491456712556365417970011239414875261142350771302852996534771528494511117760555481939871226019742658674182388275463864804287598348571254410469162516899062035905985291591761127540501457989343430864475539356715845799712562902619366252501408677865533053374957244757020093972557719765055553861757677659910871901990920419250213275676305443505489218734347766627545343197789369658127796409678545402274168823623157878052228906159282632843798357139677007884545379361970834077374904341398708649296953986035021995529333479154456188765784170949884613096038270553523703534735489158314555935760225361523492226047638417001021722181424600083060391067145739964722180716197067080580157470962388846712383811028845856913697002375310651485)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [573444381025837929695015293997080850927645567562769857685707375044552056517217434041310988012929684517455,1043086765506980984508594376337693861336596146825035598627392789875857453259351177387108643411,31437053287174132052564,51427902869701938799457691149220631660043861380347427105452734,30505942512520507390133830403011266,421300192450175735878139604328077011593633727021977881587166917335,264786191116534402437984986,188998372847026734680237390926568674663436380913772234050431140499035929015421257164698341,377257188291312268920567538058096116850998912001658203612766685184337214616316,208891302303418200366452680852441508267454626945666142748049699574762308895922592186020606,28272977318312670235145991279866731553893222775747079126473845158089503509,20609146698203598747558787767120662,24990186706874328769009290004017943,83085512767594247349213178063123264286,15543218850660583480941028987443860067942576965101454446861694329389827539761126880090,11240523021883418926152586255464219229247484771,28272963866319141632239244229180549397321355329458168432871431018975769445,380514104965992198373090666187029764421802136047609269259644393640878386325956030520715001772885570116641333480862579,83083889699401363786402350242930045812,28272963871259070317325992836587162972061430053956637227461026047647986552,1897340247535481102555741061615651766956231360256164479100398503075380910107177849,3451241805188112453025934995122336234890002397068497663269564920378234,11240795275693502025762801565176164871501034366,1238086333625290016694536680322,1897366487975846575879549422888161869750465891833932416466870690615243017401840516,3070196483124643542324197962629,3451241805188112453025934995122318954844897833304645485605171596538760,28272572868101017215188459480131403195084586199051359077017364172297384841,25560520338616711001611893169727271932058223947951141790258686699309218974784006566795,2290135965674100564229566623391872570161580953108757644192857638892927658637571024,28272572868101017215188459480131403195084586199051351993323524679753708516,231608916935483533026823860061236454985022630822704355488015636477186168239093,380875691079978400027554131339617613971413598697891399985052250864990999720958,28272572868101017215188459480042178436218980766423553957656084734402278399]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 32770905172933225625783472603414028717410412010262738653633993328776012051791503242570770539958977952928261094206722584104889263313173646505644125782049144355228924407246919855954077272990306276671327966404902957577903829658333699319602111428581077820930494333315416089825022662589479390954623270227418447529202264512382851525347494274629017745869088420299110772331417183077132545521451147047271460619729081765174426301170378232401175370174316332729495785934093184752388995309645998960878124159546884154986891098343552682228543382229426014603718231040948402998627101006129587427248783024318486504979590241440083865977027506679423322634556291581010544403855486006853380551229306402721936222321980262276012983227843980184640933985403698626382416979665634562307961186563915202799052040069260342822659961467737324403870203944474680928327645900323761490628058234366985235767019307583141933505189019033235725518178295154148978695496760430002059646180692168840526029520983051395497161161637250363529782138126820404363315130820909505712191818566433257846503839794788742203249947154729808858888853045066586666769725566510547261067333662442357063208496068744707601241812510966492570316244583659493764069301420311199291924503408298684143400641554558064472089350377281359888701105741549664209687825295764519713668592450991647102107308895002617981245227825137960669083895957230271057685047110069670154517171397031209633907089090837441407029778362664802839941643644446778428612385126517955719126755566600217165835140011911832335821749404887768276995921620538402326544742723521856637173132985565444677200720381653193779664047092624812285843976177674149742010503470582111173513630603619683384603183027363418716382397516067264564473709751017561756279552762031791865383017102192470642865120523517413372717583135041480069293774035188422195250399544956394950387290146819469442498959124692552868991409870345615791642969029426718621737009671138421392645114669136815802211360161065825006986480099240702538931195879806280716878634794121746448841099490912533360035609910979388669281536948641959771550371970699597201686326751853420464929684810664222777998213351321056521653189980653963279107852690229420734200297107938708374922476310129989743932972629607116264072064321348932355491569589664395108064150569446653966658586795457227376989763719323918985398279527468116660890679503148850875460897223662437799938216990072296633433897384343032538203143606499683650594539813743271347743053127889226389499583155136969097293131658619903271660496029044800251052735527455708604651349293563296944435451338301371807340428699503214463261406550380283108236401218657993119568861510849409163233948369172996028271734325185340101242767731084199542553766829260622328506298616196299016340042441353717305307425804000264737252679122637435780402002167754425236395375091781748849825663845103950878373912294635729349160711698906775526168679876744474528508156809099150746330845696264662288)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451241808402405413258663581592521261105883512016493815871157855761446,28272761658493222423598228198464531875783854302930552728825059379751334951,28272761658491615093235110746521442173954674189848879519434061307913876520,3451263203979461578229110515259740675011420314948144929241966394127401,421294165672377008426017504467906089031494260019306402855280096298,421294165672377008426017504472559360869514096241467858766342829099,3451292825070165915261607149132483976018801277182702237363908775949356,421299991582920203504355161582815468948308411007671026486411703342,3451241808402307333544048164705586326896145892228742216567338105222192,3451241808402405437205733552288537696053397455734392139562702076818481,28272761638740940188784178451223189771181910509119381481325891914015093810,28272761651909596863950286577901565443060658172025478120447838324379268147,3451241805188161510843636949276814287812917687988635222302302051152949,3451292827882430185147752497970449146120242313412648200039791485432890,3451263202974978180995318467715611965983587258690140659171991246255164,231610463344552616583868013894534275263256651460947730384222578138216831824958,1897365580478335363222711241002563091849770940801988035075124760985409560681296960,3451256621961232356263031458376986174812007486892829538251146141807709,28272572868101017337794093445372221925719328028018842414240246335533921565,1897340247535481102555741061615652497930128269055024826840472346276317403953411370,51428246148703092758561963418954713329300991977910796232340937,14006555826428095419675884380261888324557977034,206055327889384462457910144956625958348,23041728536384761556603573106816462,430395450176852902573913553,380875691079978400027554131339617613971413598697851753257337680797794445473235,23041411575373391781799358620022230,148890736249340806088574531049232446935,421294165672377008426017455459267450502965097392408217189029426648,3451248393433349276956623609456860387861917934585136347381402495268313,3451241810209916458938212282923658591557033170709534003442810390230490,3451241805188112453025935262796615490162262128863848452329082691958235,3451241811214865812642486231667469188086984260696759191739551752041948,421294165672377008426017455459268911054350942076897973993424729565,231611788479892338588699055934632828105754134089364611609005193441187963254238,3451241811214939372428447794332670388744287475537572891217416564946399,231608916935486825241313717080354637150450288654265651748269787774728604136928,3451292822056396949519761793662909039222610966778518962959837438064097,421299790715664671130570718837553926302983095732296797037284734434,421294166408043714634255333144696938966960000388189300491044173283,25256592967231925749066589067252242461133854763794653106753176616436710560232081634809,1897365580478335363221706855649121665136954877946752185066474237632929652921906682,463020172590127006067677706757333168137978273843113273703353089382442694405509323693880251022730179203281029532104191]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5868006505149303060973242142088236855635563118327459276286191889742955444368809883848077920690470409825865778374694904262045619568013642555439032997878429151988502095717405739361274809815781077794016571616330248453085724940667905429469681785320216217358180284134633112756295892419610631311078010413768184168696608449606279695436991638126663661947096797819985384481785757584456634464466663739894796558592303652846353496708194082996179658875948083948242289002222185232066335714046283119889827309943230912837196511562284287249728554118171634688760604666069625977185024936917176875234330223691311480580316182397812467518444152004300239945152175504428047898269759169005914294941165987624704374658054007298590697387576354711785784432056861448305429662595193801406598009191699958379679944299984599266183553558704448884992197654361628608882681470893469431405230235477276405583328167771253740825712093346444677545861438237929365003441552605352281755180843344997463540595316123977526897522829435017822577700662452006719752813217146842467194752006283684010424870121897993757618431543088211259329890886326843890339768571328531490465123379907896670813211275646009706598608561587487831586825806536756294920615758092809841618144352165065460186224446130079617380893035779531353675891983284684625399165399118111994678474943817213902534107126828604054335302817764506022856515003709351896364707320771401525663495032608717227713821173340610964161277021130285784328975265951055966507113984789279482950209178385386221615797992563171359414772668459154793571503594302179416141811919229107653815939542720538169140982617931354773680881474373981723050595338740671311819140393929612368955498723671328936562139293674183660616533825001488132505669047483924305430618803073014604239699873599393170781068578838392941274882917841811906338199431637343427369649784285121841884391849037537356732966883393438133114643446932151238307055810125113020876613451021900107398120500845396745866556622965985428017874984558802112099455062675789466165022917419590292537971840043021459487310666607319993761581395193236222915582215002848192977061475331611892991780500734268927448649658249860189118405093545785134651706895113453930969363131762260034010588285233165097813162343252254828259722367439909846738341101472676284320891400553434428352015061129886790118617443065599256821045650215742349408945491732017760870823724467416407045502291846583133639182280270498765550051736476210534140847185759598061003955394662713438573092050391553158079473924013758186876567218299997169016748669453566508800319002491566737701571526762086884946146776263425973877636915990393974630851176782413819218012264089837922825088515993011920595590666422776705669235167666504193894021963705595845917756428333532089499755355558039203749547986128327936175592425540356031438841797902743605979903588220147460589941015486271301711119590423856690055722980441743065328030234926344268736665520322623955586940294545301523107527511066824987992600468339642180260276326603766077059783463614164060597854297452468954948615556193319688339298640120142)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [421299589848409138757009294441289773186586094372057475781609043569,421298786379452860506564752776151896829996810450193273374775359095,421294165672385990084641959195135034003174420966810343553027192440,421294165672385990084418940850790916312265943273836904470683760249,3451241811214890335564295439142892098120565203046644715820856537691770,421297179441342750271372963153807143751773833374593362510012659324,28272923434629476104182251595829840790238681088717845832049423832706889343,28272572868101017215188459480042047767790083126053584021806839734454892161,3451241805188112453025934995122318954520290088719235855859539606681218,34677824888080980580525239387074898192069216374017320499759513368156616333,4179213027574021545181813355943502021864260350591328716754035386791566,31364986641621509962556556573181925974892359459672063647707944279979505296,28272572868101017215188459480042036875430216377077419188352230659554457233,28272572868101017215188459480042036875430216783121752073974979623023195794,17000250147222664851647847425767406084888016073063154067424949564646055220986629469845,28272572868101017215188459480042036878089403050426814507024963982855157401,15543218835278523295512222561624760181551453071832595852124765052675438174253572077211,231612009335734297268397368286445689923067741797117680062881440549976752961180,231608917191611255092794153113852281384268619724714921404226859890605596522143,28272572868101017215188459480042036875430216327557398879763994075319547552,127329806028066109061809655646054097927895344655139762361029676074680079807944998962247340,3451264849885753410500631257552918601357093002116271132969072335959729,28272572868101017288754236137351502672646882034274511993251547873329198805,3451286240038780710806444667741251733281798745850930430065212788750038,127328348633584936485983279323180443754851797785924286732998672176367115983380896231110376,1897340247535481102555741061615651766956231358927828919217383035525649688427411205,20446887493913919057775883061212941,231612009335734297268372848357792103375612598902974835899650726012709384402711,28272572868101419096840053354535423717947597063543242950404504469938026270,70000434636195290134148194249442083186001095530878702552121544470978867259897968800985569491487209248,3451241811013385487056210468926341982359270116447268467229057583331108,231608916935483533026823860060504366083524332561057835700196800311659783305003,28272923409944094842659939263964031304754619534222864586878989709083588396,231608916935483533026823860060505525749505890438541708082232864890465439987506,231609359065137129691780387706229557734017347249347895970186055529675390203702,15543011324999101658891630201312689277006419806498932409418057971244687037673342154559,1897343869461603366435064936089432537313882031843147934058380583723660878952707929,28272572868101619964080619220267496108302858108416998151687717219803772764,231608916935483533026823860060504366083524332479898485515426247935068457580425,421294165672377009887608361113156741932795109957348459179991283671,421294166113750692895519877936540460463663759538942527992578881496,421299991582920203504355161582815468948312039114358312984292276221,127330048698618851277302890450973910207288581058140997695016661643081997804862868804253695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 9275708958718648977663292795793538567447690016822706486438055726377415744383092311122674542020728752667500385851762863922297868720976670522801988565163917038435104060860088489824967436648427134692930027660917348930348596843868897118384001810683392372489718544022064660369717227152209499043766698249816219347542702805370476588654788310227325543918483186056237022377545965023841994869960028263010957154025142761587137285155368471720580023497796281843867021300865436641149166618058549440642850699768605707032543094925038614040164013545417544024500656075200330308934291030897995353034888537377816572266158057334623383312044652057748027654631028011649261938475112421359540564974295161500067958810077772973190583766533826591598679675694331855796268369983876805465469615535346580694202432988169329409330612602909301062159334212908231391767998554108051532823396622367079450288518974975082022514825755743105921040223489091777726161925312474685066825944175554266515128705404016787141986707210179515227935867561438836041668960375535384607465409473236396551771453139783337012335233187068593814687109287342039976767035609241250234224429602796463020146018504440527209881733888240859429633075774722251580987239318804887703630458081988810376460502969094928422664504638681384753971225936681280488344360881272713171477402495097622592011394107841969316241427582608470986995663615275187674368401645698209625276253196947430487256393924306924624209659278514510404427447331697156352819832494465877756316434132187668064241155994315453926211935234624650328212580744705041314013476180612037898072579202859015233734957973263859022917697627257981148120288339828744808525170052783222064270872555431278925585228547492979105991827642080309331314809604867502768863289247134920995331259747630788768650019050629216619218445539621632028963422180087006070263018823722900834152395157288090497226102767793216286154547928200108960127585916318093313502807291377548119814695962892348656233478428190422934781435362213707141462585405499223026432137157024364589364760550305329218823801796818180638599378735639562941628280099603485756123429971000739464638052839899117965574868356101627521906626032572120552146623645532407418955117014696692997180331681868797824003574062827869612223423928694941140816224713881913547351369241915345690983788482205537318074528894529119163205446666668928822623847963947769022627801068460022301034148737188081870166502967745443033336532762370032619312580651900979369245545811760440404329057782470375609827320846484574540821312048632136529084870490963544958583628898492212058978395566216582773023009347345206518854022588347932267817679967969829939623910242382373214791830111661036501682755313725586231713091783868255070547940105560523497294437434363666522758391905746759649097095424527215308721618547094147433639232727830608089603108911825587885389010970163098143414807805704284099918935470061536565989743030171706277350621971454349358732293845715381243833279743988888531315954170148389057978773280292033969972111317204203330590732239635207467454819845463813005682482452347300087456984014857746687522760542945190277416841275700788501476266820703858175029320)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277772272711649662643931142378858484371976513335377967378]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 275 s20 14336 (Replay.Compact.unpack 275 14336 162283749052116700482736858582886080121987760291178430934149196175955546730377347378513493659504888770976131957464385468544717161196822744773365171890037155508574686131930567800855159881876490077882335031508713378107818342160407763879448238897118572792211193718228733164537425683244844212485134452436515909299578036006110861815978943554738089735072365084847632891180825229213473815478114444775785094131032867202264640515357360937372214684220951201604830363898744897007850313525139333286873052907252322338037843640430791405654194062712159189016634971184051032102128198480364912936661932655313020998044175409576400697805394709169260672988294565377100743988484146831326282888153688578353716863000901902636944095380109995111774878928968686304385724244864034841443224136410104049062077989010033019304928302595215930642113303788680326974529190384871007421179866438732022239771526331197775312233678727221729554458022818546725954722504753152045263531687779896093391419414762796184856355283260206717669633373994413467437108881509221630684111044565346652724924654261272606420837660774600905318718305586547695118633142964308839549644582486601519280243377039960410093722434241195348139532014871414876924386498952889067912974364994908963443971623647913519780593684390006685904241805978304587685137311273807987829574913809366470016899120532673950667905878920811732456659845260154782379027240072797599050252782074639822781384774671868016203670989837877117139575444968769418490907393258266198509265954377958216943694860737262112926397906841457668620222652253)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142103675809984530044469124785492328982450979867815355602698240 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14610
  rw [show get s21 14610 = 115792089264276142103675809984530044469124785492328982450979867815355602698240 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have bit12 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089264276142103675809984530044469124785492328982450979867815355602698240 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=112 ∨ i=121 ∨ i=126 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142103675809984530044469124785492328982450979867815355602698240 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142103675809984530044469124785492328982450979867815355602698240 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142103675809984530044469124785492328982450979867815355602698240 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=112 ∨ i.val=121 ∨ i.val=126 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
